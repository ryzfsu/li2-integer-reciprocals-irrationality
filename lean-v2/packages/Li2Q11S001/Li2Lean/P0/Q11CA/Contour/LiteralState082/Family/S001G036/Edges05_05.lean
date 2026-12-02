/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G036.Coordinates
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
def q11EdgeS001G036082P05U : Rat := ((14920531236542840053 : Rat) / 9799322706259422500)
def q11EdgeS001G036082P05LogArgument : Rat := ((224347976417711525031050372589141042809 : Rat) / 96026725501411492025461870033506250000)
def q11EdgeS001G036082P05AtanArgument : Rat := ((14920531236542840053 : Rat) / 1313668160937500000)
theorem q11EdgeS001G036082P05U_exact : q11EdgeS001G036082X - pinnedEdge 5 = q11EdgeS001G036082P05U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (28 : Int) * 19598645412518845000) * (9799322706259422500 : Int) = (14920531236542840053 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 5) = N3.frac (14920531236542840053) (9799322706259422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P05U = N3.frac (14920531236542840053) (9799322706259422500) := rfl
  have hInt9 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14920531236542840053 : Int) * 9799322706259422500 = (14920531236542840053 : Int) * 9799322706259422500 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 5) = q11EdgeS001G036082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P05LogArgument_exact : q11EdgeS001G036082P05U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P05LogArgument := by
  have hBridge1 : q11EdgeS001G036082P05U = N3.frac (14920531236542840053) (9799322706259422500) := rfl
  have hInt2 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14920531236542840053 : Int) * (14920531236542840053 : Int) * (96026725501411492025461870033506250000 : Int) = (222622252380650611630171466339141042809 : Int) * 9799322706259422500 * 9799322706259422500 := rfl
  have hBridge6 : (q11EdgeS001G036082P05U * q11EdgeS001G036082P05U) = N3.frac (222622252380650611630171466339141042809) (96026725501411492025461870033506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05U ^ 2) = (q11EdgeS001G036082P05U * q11EdgeS001G036082P05U) := pow_two q11EdgeS001G036082P05U
  have hBridge8 : (q11EdgeS001G036082P05U ^ 2) = N3.frac (222622252380650611630171466339141042809) (96026725501411492025461870033506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt10 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525467264375000 : Int) * (525467264375000 : Int) * (15364276080225838724073899205361 : Int) = (276115845929746144140625000000 : Int) * 3919729082503769 * 3919729082503769 := rfl
  have hBridge14 : (q11EdgeS001G036082Y * q11EdgeS001G036082Y) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G036082Y ^ 2) = (q11EdgeS001G036082Y * q11EdgeS001G036082Y) := pow_two q11EdgeS001G036082Y
  have hBridge16 : (q11EdgeS001G036082Y ^ 2) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := hBridge15.trans hBridge14
  have hInt17 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((222622252380650611630171466339141042809 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 96026725501411492025461870033506250000) * (96026725501411492025461870033506250000 : Int) = (224347976417711525031050372589141042809 : Int) * 96026725501411492025461870033506250000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P05U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (224347976417711525031050372589141042809) (96026725501411492025461870033506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P05LogArgument = N3.frac (224347976417711525031050372589141042809) (96026725501411492025461870033506250000) := rfl
  have hInt23 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224347976417711525031050372589141042809 : Int) * 96026725501411492025461870033506250000 = (224347976417711525031050372589141042809 : Int) * 96026725501411492025461870033506250000 := rfl
  have hBridge26 : ((q11EdgeS001G036082P05U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P05AtanArgument_exact : q11EdgeS001G036082P05U / q11EdgeS001G036082Y = q11EdgeS001G036082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P05U = N3.frac (14920531236542840053) (9799322706259422500) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14920531236542840053 : Int) * 3919729082503769 * (1313668160937500000 : Int) = (14920531236542840053 : Int) * 9799322706259422500 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P05U / q11EdgeS001G036082Y) = N3.frac (14920531236542840053) (1313668160937500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P05AtanArgument = N3.frac (14920531236542840053) (1313668160937500000) := rfl
  have hInt10 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14920531236542840053 : Int) * 1313668160937500000 = (14920531236542840053 : Int) * 1313668160937500000 := rfl
  have hBridge13 : (q11EdgeS001G036082P05U / q11EdgeS001G036082Y) = q11EdgeS001G036082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P05LogK : Int := 1
def q11EdgeS001G036082P05LogDown : Rat := ((321099682733 : Rat) / 274877906944)
def q11EdgeS001G036082P05LogUp : Rat := ((1284398730933 : Rat) / 1099511627776)
def q11EdgeS001G036082P05LogY : Rat := ((46221775789 : Rat) / 595977589677)
theorem q11EdgeS001G036082P05LogK_exact : logRed q11EdgeS001G036082P05LogArgument = q11EdgeS001G036082P05LogK := by
  have hBridge1 : q11EdgeS001G036082P05LogArgument = N3.frac (224347976417711525031050372589141042809) (96026725501411492025461870033506250000) := rfl
  have hInt2 : (96026725501411492025461870033506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-32633242439714716540016494782843839911 : Int) * 224347976417711525031050372589141042809 + (76241294983977831874386698488716073263 : Int) * 96026725501411492025461870033506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P05LogArgument.num = (224347976417711525031050372589141042809 : Int) ∧ q11EdgeS001G036082P05LogArgument.den = (96026725501411492025461870033506250000 : Nat) := N3.canonical hInt2 (-32633242439714716540016494782843839911) (76241294983977831874386698488716073263) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 224347976417711525031050372589141042809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (224347976417711525031050372589141042809 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 224347976417711525031050372589141042809 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96026725501411492025461870033506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96026725501411492025461870033506250000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96026725501411492025461870033506250000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (192053451002822984050923740067012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (224347976417711525031050372589141042809 : Int) * 1 * (192053451002822984050923740067012500000 : Int) = (224347976417711525031050372589141042809 : Int) * 96026725501411492025461870033506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P05LogArgument / pow2z (1 : Int)) = N3.frac (224347976417711525031050372589141042809) (192053451002822984050923740067012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (192053451002822984050923740067012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192053451002822984050923740067012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (224347976417711525031050372589141042809 : Int) * 3 ≤ (4 : Int) * 192053451002822984050923740067012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95169874758157361110543842500626871573 rfl
  have hBridge42 : (q11EdgeS001G036082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (192053451002822984050923740067012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192053451002822984050923740067012499999 rfl
  have hInt45 : (2 : Int) * 192053451002822984050923740067012500000 ≤ (224347976417711525031050372589141042809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288937027247488606991303637633398128427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G036082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 224347976417711525031050372589141042809 : Int) - (Nat.log2 96026725501411492025461870033506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G036082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G036082P05LogDown_exact : rdn (q11EdgeS001G036082P05LogArgument / pow2z q11EdgeS001G036082P05LogK) = q11EdgeS001G036082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogArgument = N3.frac (224347976417711525031050372589141042809) (96026725501411492025461870033506250000) := rfl
  have hInt10 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192053451002822984050923740067012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224347976417711525031050372589141042809 : Int) * 1 * (192053451002822984050923740067012500000 : Int) = (224347976417711525031050372589141042809 : Int) * 96026725501411492025461870033506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P05LogArgument / pow2z q11EdgeS001G036082P05LogK) = N3.frac (224347976417711525031050372589141042809) (192053451002822984050923740067012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192053451002822984050923740067012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1284398730932 : Int) * 192053451002822984050923740067012500000 ≤ (224347976417711525031050372589141042809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152776739237835904155864003993039462784 rfl
  have hInt18 : (224347976417711525031050372589141042809 : Int) * 1099511627776 < ((1284398730932 : Int)+1) * 192053451002822984050923740067012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39276711764987079895059736073973037215 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P05LogArgument / pow2z q11EdgeS001G036082P05LogK)) = N3.frac (1284398730932) 1099511627776 := root129_rdn_cert (1284398730932 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P05LogDown = N3.frac (321099682733) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284398730932 : Int) * 274877906944 = (321099682733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P05LogArgument / pow2z q11EdgeS001G036082P05LogK)) = q11EdgeS001G036082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P05LogUp_exact : rup (q11EdgeS001G036082P05LogArgument / pow2z q11EdgeS001G036082P05LogK) = q11EdgeS001G036082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogArgument = N3.frac (224347976417711525031050372589141042809) (96026725501411492025461870033506250000) := rfl
  have hInt10 : (96026725501411492025461870033506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192053451002822984050923740067012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224347976417711525031050372589141042809 : Int) * 1 * (192053451002822984050923740067012500000 : Int) = (224347976417711525031050372589141042809 : Int) * 96026725501411492025461870033506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P05LogArgument / pow2z q11EdgeS001G036082P05LogK) = N3.frac (224347976417711525031050372589141042809) (192053451002822984050923740067012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192053451002822984050923740067012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1284398730933 : Int)-1) * 192053451002822984050923740067012500000 < (224347976417711525031050372589141042809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152776739237835904155864003993039462783 rfl
  have hInt18 : (224347976417711525031050372589141042809 : Int) * 1099511627776 ≤ (1284398730933 : Int) * 192053451002822984050923740067012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39276711764987079895059736073973037216 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P05LogArgument / pow2z q11EdgeS001G036082P05LogK)) = N3.frac (1284398730933) 1099511627776 := root129_rup_cert (1284398730933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P05LogUp = N3.frac (1284398730933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284398730933 : Int) * 1099511627776 = (1284398730933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P05LogArgument / pow2z q11EdgeS001G036082P05LogK)) = q11EdgeS001G036082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P05LogY_exact : logCoordinate q11EdgeS001G036082P05LogDown = q11EdgeS001G036082P05LogY := by
  have hBridge1 : q11EdgeS001G036082P05LogDown = N3.frac (321099682733) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((321099682733 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (46221775789 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P05LogDown - (1 : Rat)) = N3.frac (46221775789) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((321099682733 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (595977589677 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P05LogDown + (1 : Rat)) = N3.frac (595977589677) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46221775789 : Int) * 274877906944 * (595977589677 : Int) = (46221775789 : Int) * 274877906944 * (595977589677 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P05LogDown - (1 : Rat)) / (q11EdgeS001G036082P05LogDown + (1 : Rat))) = N3.frac (46221775789) (595977589677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P05LogDown = ((q11EdgeS001G036082P05LogDown - (1 : Rat)) / (q11EdgeS001G036082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P05LogDown = N3.frac (46221775789) (595977589677) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt23 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46221775789 : Int) * 595977589677 = (46221775789 : Int) * 595977589677 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P05LogDown = q11EdgeS001G036082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P05LogH0 : Rat := ((11539081842130994167134162941814452827753373410317742217424643530628328734260853522289076035596751672247455924877713372 : Rat) / 11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285)
def q11EdgeS001G036082P05LogH1 : Rat := ((10846469180950932071651359313053016270816075684553055509901086100606201035780051809784426888647 : Rat) / 32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165)
def q11EdgeS001G036082P05LogH2 : Rat := ((18334925132646157653693505191750732900761942158728217992279052406627552 : Rat) / 91280603329527028205619128979635279386417803714110760121286454324891885)
def q11EdgeS001G036082P05LogH3 : Rat := ((51639926695773667716571192848525136905719097445 : Rat) / 359788003736800986598289068430871745875565124391)
def q11EdgeS001G036082P05LogH4 : Rat := ((48472965856581106490868 : Rat) / 434120240152141371845291)
def q11EdgeS001G036082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P05LogP1 : Rat := ((2136452557088586572521 : Rat) / 355189287397206576964329)
def q11EdgeS001G036082P05LogP2 : Rat := ((4564429528690360267764560353225018392295441 : Rat) / 126159429881735410885114348670565417384938420241)
def q11EdgeS001G036082P05LogP3 : Rat := ((9751687138221172222777122090642355944876273491933275911804176761 : Rat) / 44810477998131450210031208771820955335150558186927100423176986668583289)
def q11EdgeS001G036082P05LogP4 : Rat := ((20834016922380504366761688955704723425037425750857243675225916979372570981589029384481 : Rat) / 15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081)
def q11EdgeS001G036082P05LogP5 : Rat := ((44510888728246713232315877957096707638997987304470928615325955978003814794831795271961325275303326098446601 : Rat) / 5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649)
def q11EdgeS001G036082P05LogP6 : Rat := ((95095402041748235684325981416073638175044815712362882862498159262993472785471907813819303357386746853039002822101308804932451121 : Rat) / 2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521)
theorem q11EdgeS001G036082P05LogH6_exact : hsum (q11EdgeS001G036082P05LogY ^ 2) 6 0 = q11EdgeS001G036082P05LogH6 := by
  have hBridge1 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt2 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge6 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge8 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P05LogH5_exact : hsum (q11EdgeS001G036082P05LogY ^ 2) 5 1 = q11EdgeS001G036082P05LogH5 := by
  have hBridge1 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt2 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge6 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge8 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136452557088586572521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 355189287397206576964329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH6)) = q11EdgeS001G036082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 5 0 q11EdgeS001G036082P05LogH6 q11EdgeS001G036082P05LogH5 q11EdgeS001G036082P05LogH6_exact hBridge32
theorem q11EdgeS001G036082P05LogH4_exact : hsum (q11EdgeS001G036082P05LogY ^ 2) 4 2 = q11EdgeS001G036082P05LogH4 := by
  have hBridge1 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt2 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge6 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge8 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogH4 = N3.frac (48472965856581106490868) (434120240152141371845291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3907082161369272346607619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136452557088586572521 : Int) * (1 : Int) * (3907082161369272346607619 : Int) = (2136452557088586572521 : Int) * 355189287397206576964329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH5) = N3.frac (2136452557088586572521) (3907082161369272346607619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3907082161369272346607619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (434120240152141371845291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3907082161369272346607619 + (2136452557088586572521 : Int) * 9) * (434120240152141371845291 : Int) = (48472965856581106490868 : Int) * 9 * 3907082161369272346607619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH5)) = N3.frac (48472965856581106490868) (434120240152141371845291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (434120240152141371845291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (434120240152141371845291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48472965856581106490868 : Int) * 434120240152141371845291 = (48472965856581106490868 : Int) * 434120240152141371845291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH5)) = q11EdgeS001G036082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 4 1 q11EdgeS001G036082P05LogH5 q11EdgeS001G036082P05LogH4 q11EdgeS001G036082P05LogH5_exact hBridge32
theorem q11EdgeS001G036082P05LogH3_exact : hsum (q11EdgeS001G036082P05LogY ^ 2) 3 3 = q11EdgeS001G036082P05LogH3 := by
  have hBridge1 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt2 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge6 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge8 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogH3 = N3.frac (51639926695773667716571192848525136905719097445) (359788003736800986598289068430871745875565124391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P05LogH4 = N3.frac (48472965856581106490868) (434120240152141371845291) := rfl
  have hInt19 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434120240152141371845291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51398286248114426656898438347267392267937874913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136452557088586572521 : Int) * (48472965856581106490868 : Int) * (51398286248114426656898438347267392267937874913 : Int) = (34520063951320151381822071608249233968746076 : Int) * 355189287397206576964329 * 434120240152141371845291 := rfl
  have hBridge23 : ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH4) = N3.frac (34520063951320151381822071608249233968746076) (51398286248114426656898438347267392267937874913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51398286248114426656898438347267392267937874913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359788003736800986598289068430871745875565124391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51398286248114426656898438347267392267937874913 + (34520063951320151381822071608249233968746076 : Int) * 7) * (359788003736800986598289068430871745875565124391 : Int) = (51639926695773667716571192848525136905719097445 : Int) * 7 * 51398286248114426656898438347267392267937874913 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH4)) = N3.frac (51639926695773667716571192848525136905719097445) (359788003736800986598289068430871745875565124391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359788003736800986598289068430871745875565124391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359788003736800986598289068430871745875565124391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51639926695773667716571192848525136905719097445 : Int) * 359788003736800986598289068430871745875565124391 = (51639926695773667716571192848525136905719097445 : Int) * 359788003736800986598289068430871745875565124391 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH4)) = q11EdgeS001G036082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 3 2 q11EdgeS001G036082P05LogH4 q11EdgeS001G036082P05LogH3 q11EdgeS001G036082P05LogH4_exact hBridge32
theorem q11EdgeS001G036082P05LogH2_exact : hsum (q11EdgeS001G036082P05LogY ^ 2) 2 4 = q11EdgeS001G036082P05LogH2 := by
  have hBridge1 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt2 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge6 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge8 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogH2 = N3.frac (18334925132646157653693505191750732900761942158728217992279052406627552) (91280603329527028205619128979635279386417803714110760121286454324891885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P05LogH3 = N3.frac (51639926695773667716571192848525136905719097445) (359788003736800986598289068430871745875565124391) := rfl
  have hInt19 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359788003736800986598289068430871745875565124391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18256120665905405641123825795927055877283560742822152024257290864978377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136452557088586572521 : Int) * (51639926695773667716571192848525136905719097445 : Int) * (18256120665905405641123825795927055877283560742822152024257290864978377 : Int) = (15760893348150402513935879164735404695676283181213193604352308329835 : Int) * 355189287397206576964329 * 359788003736800986598289068430871745875565124391 := rfl
  have hBridge23 : ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH3) = N3.frac (15760893348150402513935879164735404695676283181213193604352308329835) (18256120665905405641123825795927055877283560742822152024257290864978377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18256120665905405641123825795927055877283560742822152024257290864978377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91280603329527028205619128979635279386417803714110760121286454324891885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18256120665905405641123825795927055877283560742822152024257290864978377 + (15760893348150402513935879164735404695676283181213193604352308329835 : Int) * 5) * (91280603329527028205619128979635279386417803714110760121286454324891885 : Int) = (18334925132646157653693505191750732900761942158728217992279052406627552 : Int) * 5 * 18256120665905405641123825795927055877283560742822152024257290864978377 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH3)) = N3.frac (18334925132646157653693505191750732900761942158728217992279052406627552) (91280603329527028205619128979635279386417803714110760121286454324891885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91280603329527028205619128979635279386417803714110760121286454324891885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91280603329527028205619128979635279386417803714110760121286454324891885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18334925132646157653693505191750732900761942158728217992279052406627552 : Int) * 91280603329527028205619128979635279386417803714110760121286454324891885 = (18334925132646157653693505191750732900761942158728217992279052406627552 : Int) * 91280603329527028205619128979635279386417803714110760121286454324891885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH3)) = q11EdgeS001G036082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 2 3 q11EdgeS001G036082P05LogH3 q11EdgeS001G036082P05LogH2 q11EdgeS001G036082P05LogH3_exact hBridge32
theorem q11EdgeS001G036082P05LogH1_exact : hsum (q11EdgeS001G036082P05LogY ^ 2) 1 5 = q11EdgeS001G036082P05LogH1 := by
  have hBridge1 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt2 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge6 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge8 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogH1 = N3.frac (10846469180950932071651359313053016270816075684553055509901086100606201035780051809784426888647) (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P05LogH2 = N3.frac (18334925132646157653693505191750732900761942158728217992279052406627552) (91280603329527028205619128979635279386417803714110760121286454324891885) := rfl
  have hInt19 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91280603329527028205619128979635279386417803714110760121286454324891885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136452557088586572521 : Int) * (18334925132646157653693505191750732900761942158728217992279052406627552 : Int) * (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 : Int) = (39171697683669675870388874050829547513632594884369249682858972347978562511139335216284698592 : Int) * 355189287397206576964329 * 91280603329527028205619128979635279386417803714110760121286454324891885 := rfl
  have hBridge23 : ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH2) = N3.frac (39171697683669675870388874050829547513632594884369249682858972347978562511139335216284698592) (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 + (39171697683669675870388874050829547513632594884369249682858972347978562511139335216284698592 : Int) * 3) * (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 : Int) = (10846469180950932071651359313053016270816075684553055509901086100606201035780051809784426888647 : Int) * 3 * 32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH2)) = N3.frac (10846469180950932071651359313053016270816075684553055509901086100606201035780051809784426888647) (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10846469180950932071651359313053016270816075684553055509901086100606201035780051809784426888647 : Int) * 32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 = (10846469180950932071651359313053016270816075684553055509901086100606201035780051809784426888647 : Int) * 32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH2)) = q11EdgeS001G036082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 1 4 q11EdgeS001G036082P05LogH2 q11EdgeS001G036082P05LogH1 q11EdgeS001G036082P05LogH2_exact hBridge32
theorem q11EdgeS001G036082P05LogH0_exact : hsum (q11EdgeS001G036082P05LogY ^ 2) 0 6 = q11EdgeS001G036082P05LogH0 := by
  have hBridge1 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt2 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge6 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge8 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P05LogH0 = N3.frac (11539081842130994167134162941814452827753373410317742217424643530628328734260853522289076035596751672247455924877713372) (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P05LogH1 = N3.frac (10846469180950932071651359313053016270816075684553055509901086100606201035780051809784426888647) (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165) := rfl
  have hInt19 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2136452557088586572521 : Int) * (10846469180950932071651359313053016270816075684553055509901086100606201035780051809784426888647 : Int) * (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 : Int) = (23172966817025166044707955032605767998361609140761342110773398188117268650336356508724851320482042850326549857069087 : Int) * 355189287397206576964329 * 32421892449801787187342911317006560169907329269006058780654681384774667419806737423704426570165 := rfl
  have hBridge23 : ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH1) = N3.frac (23172966817025166044707955032605767998361609140761342110773398188117268650336356508724851320482042850326549857069087) (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 + (23172966817025166044707955032605767998361609140761342110773398188117268650336356508724851320482042850326549857069087 : Int) * 1) * (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 : Int) = (11539081842130994167134162941814452827753373410317742217424643530628328734260853522289076035596751672247455924877713372 : Int) * 1 * 11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH1)) = N3.frac (11539081842130994167134162941814452827753373410317742217424643530628328734260853522289076035596751672247455924877713372) (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11539081842130994167134162941814452827753373410317742217424643530628328734260853522289076035596751672247455924877713372 : Int) * 11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 = (11539081842130994167134162941814452827753373410317742217424643530628328734260853522289076035596751672247455924877713372 : Int) * 11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P05LogY ^ 2) * q11EdgeS001G036082P05LogH1)) = q11EdgeS001G036082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 0 5 q11EdgeS001G036082P05LogH1 q11EdgeS001G036082P05LogH0 q11EdgeS001G036082P05LogH1_exact hBridge32
theorem q11EdgeS001G036082P05LogP0_exact : (q11EdgeS001G036082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P05LogP0 := by
  have hBridge1 : q11EdgeS001G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P05LogP1_exact : (q11EdgeS001G036082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P05LogP1 := by
  have hBridge1 : q11EdgeS001G036082P05LogP1 = N3.frac (2136452557088586572521) (355189287397206576964329) := rfl
  have hBridge2 : q11EdgeS001G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt4 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge8 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge10 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2136452557088586572521 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 1 * 355189287397206576964329 := rfl
  have hBridge15 : (q11EdgeS001G036082P05LogP0 * (q11EdgeS001G036082P05LogY ^ 2)) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2136452557088586572521 : Int) * 355189287397206576964329 = (2136452557088586572521 : Int) * 355189287397206576964329 := rfl
  have hBridge19 : (q11EdgeS001G036082P05LogP0 * (q11EdgeS001G036082P05LogY ^ 2)) = q11EdgeS001G036082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 0 q11EdgeS001G036082P05LogP0 q11EdgeS001G036082P05LogP1 q11EdgeS001G036082P05LogP0_exact hBridge19
theorem q11EdgeS001G036082P05LogP2_exact : (q11EdgeS001G036082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P05LogP2 := by
  have hBridge1 : q11EdgeS001G036082P05LogP2 = N3.frac (4564429528690360267764560353225018392295441) (126159429881735410885114348670565417384938420241) := rfl
  have hBridge2 : q11EdgeS001G036082P05LogP1 = N3.frac (2136452557088586572521) (355189287397206576964329) := rfl
  have hBridge3 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt4 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge8 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge10 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge9.trans hBridge8
  have hInt11 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126159429881735410885114348670565417384938420241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2136452557088586572521 : Int) * (2136452557088586572521 : Int) * (126159429881735410885114348670565417384938420241 : Int) = (4564429528690360267764560353225018392295441 : Int) * 355189287397206576964329 * 355189287397206576964329 := rfl
  have hBridge15 : (q11EdgeS001G036082P05LogP1 * (q11EdgeS001G036082P05LogY ^ 2)) = N3.frac (4564429528690360267764560353225018392295441) (126159429881735410885114348670565417384938420241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126159429881735410885114348670565417384938420241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126159429881735410885114348670565417384938420241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4564429528690360267764560353225018392295441 : Int) * 126159429881735410885114348670565417384938420241 = (4564429528690360267764560353225018392295441 : Int) * 126159429881735410885114348670565417384938420241 := rfl
  have hBridge19 : (q11EdgeS001G036082P05LogP1 * (q11EdgeS001G036082P05LogY ^ 2)) = q11EdgeS001G036082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 1 q11EdgeS001G036082P05LogP1 q11EdgeS001G036082P05LogP2 q11EdgeS001G036082P05LogP1_exact hBridge19
theorem q11EdgeS001G036082P05LogP3_exact : (q11EdgeS001G036082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P05LogP3 := by
  have hBridge1 : q11EdgeS001G036082P05LogP3 = N3.frac (9751687138221172222777122090642355944876273491933275911804176761) (44810477998131450210031208771820955335150558186927100423176986668583289) := rfl
  have hBridge2 : q11EdgeS001G036082P05LogP2 = N3.frac (4564429528690360267764560353225018392295441) (126159429881735410885114348670565417384938420241) := rfl
  have hBridge3 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt4 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge8 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge10 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge9.trans hBridge8
  have hInt11 : (126159429881735410885114348670565417384938420241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44810477998131450210031208771820955335150558186927100423176986668583289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4564429528690360267764560353225018392295441 : Int) * (2136452557088586572521 : Int) * (44810477998131450210031208771820955335150558186927100423176986668583289 : Int) = (9751687138221172222777122090642355944876273491933275911804176761 : Int) * 126159429881735410885114348670565417384938420241 * 355189287397206576964329 := rfl
  have hBridge15 : (q11EdgeS001G036082P05LogP2 * (q11EdgeS001G036082P05LogY ^ 2)) = N3.frac (9751687138221172222777122090642355944876273491933275911804176761) (44810477998131450210031208771820955335150558186927100423176986668583289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44810477998131450210031208771820955335150558186927100423176986668583289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44810477998131450210031208771820955335150558186927100423176986668583289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9751687138221172222777122090642355944876273491933275911804176761 : Int) * 44810477998131450210031208771820955335150558186927100423176986668583289 = (9751687138221172222777122090642355944876273491933275911804176761 : Int) * 44810477998131450210031208771820955335150558186927100423176986668583289 := rfl
  have hBridge19 : (q11EdgeS001G036082P05LogP2 * (q11EdgeS001G036082P05LogY ^ 2)) = q11EdgeS001G036082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 2 q11EdgeS001G036082P05LogP2 q11EdgeS001G036082P05LogP3 q11EdgeS001G036082P05LogP2_exact hBridge19
theorem q11EdgeS001G036082P05LogP4_exact : (q11EdgeS001G036082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P05LogP4 := by
  have hBridge1 : q11EdgeS001G036082P05LogP4 = N3.frac (20834016922380504366761688955704723425037425750857243675225916979372570981589029384481) (15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081) := rfl
  have hBridge2 : q11EdgeS001G036082P05LogP3 = N3.frac (9751687138221172222777122090642355944876273491933275911804176761) (44810477998131450210031208771820955335150558186927100423176986668583289) := rfl
  have hBridge3 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt4 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge8 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge10 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge9.trans hBridge8
  have hInt11 : (44810477998131450210031208771820955335150558186927100423176986668583289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9751687138221172222777122090642355944876273491933275911804176761 : Int) * (2136452557088586572521 : Int) * (15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081 : Int) = (20834016922380504366761688955704723425037425750857243675225916979372570981589029384481 : Int) * 44810477998131450210031208771820955335150558186927100423176986668583289 * 355189287397206576964329 := rfl
  have hBridge15 : (q11EdgeS001G036082P05LogP3 * (q11EdgeS001G036082P05LogY ^ 2)) = N3.frac (20834016922380504366761688955704723425037425750857243675225916979372570981589029384481) (15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20834016922380504366761688955704723425037425750857243675225916979372570981589029384481 : Int) * 15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081 = (20834016922380504366761688955704723425037425750857243675225916979372570981589029384481 : Int) * 15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081 := rfl
  have hBridge19 : (q11EdgeS001G036082P05LogP3 * (q11EdgeS001G036082P05LogY ^ 2)) = q11EdgeS001G036082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 3 q11EdgeS001G036082P05LogP3 q11EdgeS001G036082P05LogP4 q11EdgeS001G036082P05LogP3_exact hBridge19
theorem q11EdgeS001G036082P05LogP5_exact : (q11EdgeS001G036082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P05LogP5 := by
  have hBridge1 : q11EdgeS001G036082P05LogP5 = N3.frac (44510888728246713232315877957096707638997987304470928615325955978003814794831795271961325275303326098446601) (5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649) := rfl
  have hBridge2 : q11EdgeS001G036082P05LogP4 = N3.frac (20834016922380504366761688955704723425037425750857243675225916979372570981589029384481) (15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081) := rfl
  have hBridge3 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt4 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge8 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge10 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge9.trans hBridge8
  have hInt11 : (15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20834016922380504366761688955704723425037425750857243675225916979372570981589029384481 : Int) * (2136452557088586572521 : Int) * (5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649 : Int) = (44510888728246713232315877957096707638997987304470928615325955978003814794831795271961325275303326098446601 : Int) * 15916201748084513710150156464712311356136325277512065219594116316162109460632398371636718498081 * 355189287397206576964329 := rfl
  have hBridge15 : (q11EdgeS001G036082P05LogP4 * (q11EdgeS001G036082P05LogY ^ 2)) = N3.frac (44510888728246713232315877957096707638997987304470928615325955978003814794831795271961325275303326098446601) (5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44510888728246713232315877957096707638997987304470928615325955978003814794831795271961325275303326098446601 : Int) * 5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649 = (44510888728246713232315877957096707638997987304470928615325955978003814794831795271961325275303326098446601 : Int) * 5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649 := rfl
  have hBridge19 : (q11EdgeS001G036082P05LogP4 * (q11EdgeS001G036082P05LogY ^ 2)) = q11EdgeS001G036082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 4 q11EdgeS001G036082P05LogP4 q11EdgeS001G036082P05LogP5 q11EdgeS001G036082P05LogP4_exact hBridge19
theorem q11EdgeS001G036082P05LogP6_exact : (q11EdgeS001G036082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P05LogP6 := by
  have hBridge1 : q11EdgeS001G036082P05LogP6 = N3.frac (95095402041748235684325981416073638175044815712362882862498159262993472785471907813819303357386746853039002822101308804932451121) (2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521) := rfl
  have hBridge2 : q11EdgeS001G036082P05LogP5 = N3.frac (44510888728246713232315877957096707638997987304470928615325955978003814794831795271961325275303326098446601) (5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649) := rfl
  have hBridge3 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hInt4 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge8 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge10 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge9.trans hBridge8
  have hInt11 : (5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44510888728246713232315877957096707638997987304470928615325955978003814794831795271961325275303326098446601 : Int) * (2136452557088586572521 : Int) * (2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521 : Int) = (95095402041748235684325981416073638175044815712362882862498159262993472785471907813819303357386746853039002822101308804932451121 : Int) * 5653264356972312055080277902601997647516096702395972429699536246834285628572435699564899672281077818067681693191952649 * 355189287397206576964329 := rfl
  have hBridge15 : (q11EdgeS001G036082P05LogP5 * (q11EdgeS001G036082P05LogY ^ 2)) = N3.frac (95095402041748235684325981416073638175044815712362882862498159262993472785471907813819303357386746853039002822101308804932451121) (2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95095402041748235684325981416073638175044815712362882862498159262993472785471907813819303357386746853039002822101308804932451121 : Int) * 2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521 = (95095402041748235684325981416073638175044815712362882862498159262993472785471907813819303357386746853039002822101308804932451121 : Int) * 2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521 := rfl
  have hBridge19 : (q11EdgeS001G036082P05LogP5 * (q11EdgeS001G036082P05LogY ^ 2)) = q11EdgeS001G036082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05LogY ^ 2) 5 q11EdgeS001G036082P05LogP5 q11EdgeS001G036082P05LogP6 q11EdgeS001G036082P05LogP5_exact hBridge19
def q11EdgeS001G036082P05LogPositive : QI := ⟨((116626815913 : Rat) / 137438953472), ((466507263653 : Rat) / 549755813888)⟩
theorem q11EdgeS001G036082P05LogPositive_exact : logPos q11EdgeS001G036082P05LogArgument q11EdgeS001G036082P05LogK = q11EdgeS001G036082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P05LogArgument q11EdgeS001G036082P05LogK q11EdgeS001G036082P05LogDown q11EdgeS001G036082P05LogUp q11EdgeS001G036082P05LogY q11EdgeS001G036082P05LogH0 q11EdgeS001G036082P05LogP6 q11EdgeS001G036082P05LogPositive
    q11EdgeS001G036082P05LogDown_exact q11EdgeS001G036082P05LogUp_exact q11EdgeS001G036082P05LogY_exact q11EdgeS001G036082P05LogH0_exact q11EdgeS001G036082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P05LogDown = N3.frac (321099682733) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G036082P05LogUp = N3.frac (1284398730933) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082P05LogY = N3.frac (46221775789) (595977589677) := rfl
  have hBridge7 : q11EdgeS001G036082P05LogH0 = N3.frac (11539081842130994167134162941814452827753373410317742217424643530628328734260853522289076035596751672247455924877713372) (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285) := rfl
  have hBridge8 : q11EdgeS001G036082P05LogP6 = N3.frac (95095402041748235684325981416073638175044815712362882862498159262993472785471907813819303357386746853039002822101308804932451121) (2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (321099682733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321099682732 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (595977589677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595977589676 rfl
  have hInt15 : (0 : Int) * 595977589677 ≤ (46221775789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46221775789 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G036082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46221775789 : Int) * (11539081842130994167134162941814452827753373410317742217424643530628328734260853522289076035596751672247455924877713372 : Int) * (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 : Int) = (533356853717899906360942072178740291444133462360100980022501562275951965046791334147016586561326038611332721485357294723591150508 : Int) * 595977589677 * 11515908875313969001089454986781847059755011801176980875313870132440211465610517165780351184276269629397129375020644285 := rfl
  have hBridge21 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0) = N3.frac (533356853717899906360942072178740291444133462360100980022501562275951965046791334147016586561326038611332721485357294723591150508) (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (533356853717899906360942072178740291444133462360100980022501562275951965046791334147016586561326038611332721485357294723591150508 : Int) * (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 : Int) = (1066713707435799812721884144357480582888266924720201960045003124551903930093582668294033173122652077222665442970714589447182301016 : Int) * 1 * 6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) = N3.frac (1066713707435799812721884144357480582888266924720201960045003124551903930093582668294033173122652077222665442970714589447182301016) (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1196710447842342365539238348107991535519015004699126917520564666740340188785672510673569892575262427302370243184269513973040853104168420731126214345810717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46221775789 : Int) * (95095402041748235684325981416073638175044815712362882862498159262993472785471907813819303357386746853039002822101308804932451121 : Int) * (1196710447842342365539238348107991535519015004699126917520564666740340188785672510673569892575262427302370243184269513973040853104168420731126214345810717 : Int) = (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469 : Int) * 595977589677 * 2007978938421022781492889198283772291781429994615282104451781125659885118119651787286527702944016528126984744123156688366118704977522330057521 := rfl
  have hBridge31 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) = N3.frac (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469) (1196710447842342365539238348107991535519015004699126917520564666740340188785672510673569892575262427302370243184269513973040853104168420731126214345810717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (595977589677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (46221775789 : Int) * (46221775789 : Int) * (355189287397206576964329 : Int) = (2136452557088586572521 : Int) * 595977589677 * 595977589677 := rfl
  have hBridge36 : (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) = N3.frac (2136452557088586572521) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G036082P05LogY ^ 2) = (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogY) := pow_two q11EdgeS001G036082P05LogY
  have hBridge38 : (q11EdgeS001G036082P05LogY ^ 2) = N3.frac (2136452557088586572521) (355189287397206576964329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 355189287397206576964329 - (2136452557088586572521 : Int) * 1) * (355189287397206576964329 : Int) = (353052834840117990391808 : Int) * 1 * 355189287397206576964329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2)) = N3.frac (353052834840117990391808) (355189287397206576964329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1196710447842342365539238348107991535519015004699126917520564666740340188785672510673569892575262427302370243184269513973040853104168420731126214345810717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (355189287397206576964329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1189512271582233943395479838186018199248452957633955888344984989960088222132714551719441805092981125335450404507165966350036741506323817837018096424976384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (353052834840117990391808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469 : Int) * 355189287397206576964329 * (1189512271582233943395479838186018199248452957633955888344984989960088222132714551719441805092981125335450404507165966350036741506323817837018096424976384 : Int) = (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469 : Int) * 1196710447842342365539238348107991535519015004699126917520564666740340188785672510673569892575262427302370243184269513973040853104168420731126214345810717 * (353052834840117990391808 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))) = N3.frac (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469) (1189512271582233943395479838186018199248452957633955888344984989960088222132714551719441805092981125335450404507165966350036741506323817837018096424976384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1189512271582233943395479838186018199248452957633955888344984989960088222132714551719441805092981125335450404507165966350036741506323817837018096424976384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469 : Int) * (594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192 : Int) = (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469 : Int) * 1 * 1189512271582233943395479838186018199248452957633955888344984989960088222132714551719441805092981125335450404507165966350036741506323817837018096424976384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2)))) = N3.frac (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469) (594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G036082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G036082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G036082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G036082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1284398730933 : Int) * 274877906944 - (321099682733 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G036082P05LogUp - q11EdgeS001G036082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1284398730932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (321099682733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1284398730932 : Int) = (1 : Int) * 1099511627776 * (321099682733 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G036082P05LogUp - q11EdgeS001G036082P05LogDown) / q11EdgeS001G036082P05LogDown) = N3.frac (1) (1284398730932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1066713707435799812721884144357480582888266924720201960045003124551903930093582668294033173122652077222665442970714589447182301016 : Int) * 594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192 - (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469 : Int) * 6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945) * (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) = (5084185028035546786249264090166724148360970826128459123926900376709780287380679285802169525832657972584790924911230437828112788518778588678874212788417733 : Int) * 6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 * 594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) = N3.frac (5084185028035546786249264090166724148360970826128459123926900376709780287380679285802169525832657972584790924911230437828112788518778588678874212788417733) (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G036082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5084185028035546786249264090166724148360970826128459123926900376709780287380679285802169525832657972584790924911230437828112788518778588678874212788417733 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560) * (3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 : Int) = (2647221532199314655481310986053565747612564579310281095208823665696236892361037202485332127274981008112146363379574615848738675363554066145559958212641819756173489457077 : Int) * 32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) + ((q11EdgeS001G036082P05LogK : Rat) * L2.lo)) = N3.frac (2647221532199314655481310986053565747612564579310281095208823665696236892361037202485332127274981008112146363379574615848738675363554066145559958212641819756173489457077) (3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1066713707435799812721884144357480582888266924720201960045003124551903930093582668294033173122652077222665442970714589447182301016 : Int) * 594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192 + (4395478351738499767387244494601136424440432606883661487076060433879297784060555819528432995545305150001270121715304949425039293005063709469 : Int) * 6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945) * (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) = (5084185028036030288867955325141136745255376951135147571513657579473358654028406008558416186972806100214300908477730577541501472063215343001104769796459323 : Int) * 6863223614449591171877588770083833105690841323386147413765485992378317995586735595723207123611563635397059227547736993089905045945 * 594756135791116971697739919093009099624226478816977944172492494980044111066357275859720902546490562667725202253582983175018370753161908918509048212488192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) = N3.frac (5084185028036030288867955325141136745255376951135147571513657579473358654028406008558416186972806100214300908477730577541501472063215343001104769796459323) (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1284398730932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5084185028036030288867955325141136745255376951135147571513657579473358654028406008558416186972806100214300908477730577541501472063215343001104769796459323 : Int) * 1284398730932 + (1 : Int) * 32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560) * (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) = (5084185028061498694185340588896086603957356695516463905088315477210384543592306696186076959654592237997722961949066174617856637565024112419413157482777403 : Int) * 32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 * 1284398730932 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) + ((q11EdgeS001G036082P05LogUp - q11EdgeS001G036082P05LogDown) / q11EdgeS001G036082P05LogDown)) = N3.frac (5084185028061498694185340588896086603957356695516463905088315477210384543592306696186076959654592237997722961949066174617856637565024112419413157482777403) (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G036082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5084185028061498694185340588896086603957356695516463905088315477210384543592306696186076959654592237997722961949066174617856637565024112419413157482777403 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560) * (3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 : Int) = (2647221532201789622290468175060168405792778656777066552976381530537272548635939021486321074183033825989459661288156608735898855948479964489138769389493433276845142980683 : Int) * 32711587468511433443375695550115500479332456334933786929487087223902426108649650172284649640056980946724886123947064074626010391423904990517997651686850560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) + ((q11EdgeS001G036082P05LogUp - q11EdgeS001G036082P05LogDown) / q11EdgeS001G036082P05LogDown)) + ((q11EdgeS001G036082P05LogK : Rat) * L2.hi)) = N3.frac (2647221532201789622290468175060168405792778656777066552976381530537272548635939021486321074183033825989459661288156608735898855948479964489138769389493433276845142980683) (3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933014527304 : Int) * 3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 ≤ (2647221532199314655481310986053565747612564579310281095208823665696236892361037202485332127274981008112146363379574615848738675363554066145559958212641819756173489457077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1156002154285879618256044835826106215528341383624645733477978256335511278497816184818486283470084933497719040168093970783773673131310928644469993137108818008706752970752 rfl
  have hInt114 : (2647221532199314655481310986053565747612564579310281095208823665696236892361037202485332127274981008112146363379574615848738675363554066145559958212641819756173489457077 : Int) * 1099511627776 < ((933014527304 : Int)+1) * 3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963617927473709905381316266289095780257606066530019920655540651583650146963919557014690295057077708668884632235915283159289146485379229295249936718891181991293247029247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) + ((q11EdgeS001G036082P05LogK : Rat) * L2.lo))) = N3.frac (933014527304) 1099511627776 := root129_rdn_cert (933014527304 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933014527306 : Int)-1) * 3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 < (2647221532201789622290468175060168405792778656777066552976381530537272548635939021486321074183033825989459661288156608735898855948479964489138769389493433276845142980683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757636857554283721920864841086606491397835177642831094982573260890077397396763611642505691811339536326918807087628761822697149602061565107809856206848808570225854251007 rfl
  have hInt118 : (2647221532201789622290468175060168405792778656777066552976381530537272548635939021486321074183033825989459661288156608735898855948479964489138769389493433276845142980683 : Int) * 1099511627776 ≤ (933014527306 : Int) * 3119620081759589523637361102115201995785947450154665654133518907919161425461735741833176578527162642166603672404009253943062819616690157939719929856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2361983224205305801716496261028595504388112272511834559150945647029084028064972130190670886715823105839684865316380492120365670014628592831910073649151191429774145748992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) + ((q11EdgeS001G036082P05LogUp - q11EdgeS001G036082P05LogDown) / q11EdgeS001G036082P05LogDown)) + ((q11EdgeS001G036082P05LogK : Rat) * L2.hi))) = N3.frac (933014527306) 1099511627776 := root129_rup_cert (933014527306 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G036082P05LogPositive.lo = N3.frac (116626815913) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G036082P05LogPositive.hi = N3.frac (466507263653) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933014527304 : Int) * 137438953472 = (116626815913 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) + ((q11EdgeS001G036082P05LogK : Rat) * L2.lo))) = q11EdgeS001G036082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933014527306 : Int) * 549755813888 = (466507263653 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082P05LogY * q11EdgeS001G036082P05LogP6) / ((1 : Rat) - (q11EdgeS001G036082P05LogY ^ 2))))) + ((q11EdgeS001G036082P05LogUp - q11EdgeS001G036082P05LogDown) / q11EdgeS001G036082P05LogDown)) + ((q11EdgeS001G036082P05LogK : Rat) * L2.hi))) = q11EdgeS001G036082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G036082P05LogValue : QI := ⟨((116626815913 : Rat) / 137438953472), ((466507263653 : Rat) / 549755813888)⟩
theorem q11EdgeS001G036082P05LogValue_exact : logI q11EdgeS001G036082P05LogArgument = q11EdgeS001G036082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P05LogArgument q11EdgeS001G036082P05LogK q11EdgeS001G036082P05LogPositive q11EdgeS001G036082P05LogValue q11EdgeS001G036082P05LogK_exact q11EdgeS001G036082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P05LogArgument = N3.frac (224347976417711525031050372589141042809) (96026725501411492025461870033506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96026725501411492025461870033506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96026725501411492025461870033506249999 rfl
  have hInt7 : (0 : Int) * 96026725501411492025461870033506250000 < (224347976417711525031050372589141042809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224347976417711525031050372589141042808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P05LogPositive.lo = N3.frac (116626815913) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G036082P05LogPositive.hi = N3.frac (466507263653) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G036082P05LogValue.lo = N3.frac (116626815913) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G036082P05LogValue.hi = N3.frac (466507263653) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (116626815913 : Int) * 137438953472 = (116626815913 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G036082P05LogPositive.lo = q11EdgeS001G036082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (466507263653 : Int) * 549755813888 = (466507263653 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G036082P05LogPositive.hi = q11EdgeS001G036082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P05AtanMagnitude : Rat := ((14920531236542840053 : Rat) / 1313668160937500000)
def q11EdgeS001G036082P05AtanReduced : Rat := ((1313668160937500000 : Rat) / 14920531236542840053)
def q11EdgeS001G036082P05AtanRatio : Rat := ((1313668160937500000 : Rat) / 14920531236542840053)
def q11EdgeS001G036082P05AtanDown : Rat := ((96805763487 : Rat) / 1099511627776)
def q11EdgeS001G036082P05AtanUp : Rat := ((3025180109 : Rat) / 34359738368)
def q11EdgeS001G036082P05AtanIndex : Nat := 0
theorem q11EdgeS001G036082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P05AtanArgument = q11EdgeS001G036082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P05AtanArgument = N3.frac (14920531236542840053) (1313668160937500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1313668160937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313668160937499999 rfl
  have hInt5 : (0 : Int) * 1313668160937500000 ≤ (14920531236542840053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14920531236542840053 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P05AtanMagnitude = N3.frac (14920531236542840053) (1313668160937500000) := rfl
  have hInt8 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14920531236542840053 : Int) * 1313668160937500000 = (14920531236542840053 : Int) * 1313668160937500000 := rfl
  have hBridge11 : q11EdgeS001G036082P05AtanArgument = q11EdgeS001G036082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P05AtanMagnitude = q11EdgeS001G036082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P05AtanMagnitude = N3.frac (14920531236542840053) (1313668160937500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1313668160937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313668160937499999 rfl
  have hInt5 : (1 : Int) * 1313668160937500000 < (14920531236542840053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13606863075605340052 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1313668160937500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1313668160937500000 * (14920531236542840053 : Int) = (1313668160937500000 : Int) * 1 * (14920531236542840053 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P05AtanMagnitude) = N3.frac (1313668160937500000) (14920531236542840053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P05AtanReduced = N3.frac (1313668160937500000) (14920531236542840053) := rfl
  have hInt14 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1313668160937500000 : Int) * 14920531236542840053 = (1313668160937500000 : Int) * 14920531236542840053 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P05AtanMagnitude) = q11EdgeS001G036082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P05AtanIndex_exact : atIdx q11EdgeS001G036082P05AtanReduced = q11EdgeS001G036082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P05AtanReduced = N3.frac (1313668160937500000) (14920531236542840053) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14920531236542840053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14920531236542840052 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1313668160937500000 : Int) * 8 < (1 : Int) * 14920531236542840053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4411185949042840052 rfl
  have hBridge13 : q11EdgeS001G036082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P05AtanIndex]
theorem q11EdgeS001G036082P05AtanRatio_exact : (q11EdgeS001G036082P05AtanReduced - (q11EdgeS001G036082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P05AtanReduced * ((q11EdgeS001G036082P05AtanIndex : Rat) / 4)) = q11EdgeS001G036082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P05AtanReduced = N3.frac (1313668160937500000) (14920531236542840053) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1313668160937500000 : Int) * 1 - (0 : Int) * 14920531236542840053) * (14920531236542840053 : Int) = (1313668160937500000 : Int) * 14920531236542840053 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P05AtanReduced - ((q11EdgeS001G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1313668160937500000) (14920531236542840053) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1313668160937500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14920531236542840053 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P05AtanReduced * ((q11EdgeS001G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P05AtanReduced * ((q11EdgeS001G036082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1313668160937500000 : Int) * 1 * (14920531236542840053 : Int) = (1313668160937500000 : Int) * 14920531236542840053 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P05AtanReduced - ((q11EdgeS001G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P05AtanReduced * ((q11EdgeS001G036082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1313668160937500000) (14920531236542840053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P05AtanRatio = N3.frac (1313668160937500000) (14920531236542840053) := rfl
  have hInt35 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14920531236542840053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1313668160937500000 : Int) * 14920531236542840053 = (1313668160937500000 : Int) * 14920531236542840053 := rfl
  have hBridge38 : ((q11EdgeS001G036082P05AtanReduced - ((q11EdgeS001G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P05AtanReduced * ((q11EdgeS001G036082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P05AtanDown_exact : rdn q11EdgeS001G036082P05AtanRatio = q11EdgeS001G036082P05AtanDown := by
  have hBridge1 : q11EdgeS001G036082P05AtanRatio = N3.frac (1313668160937500000) (14920531236542840053) := rfl
  have hInt2 : 0 < (14920531236542840053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96805763487 : Int) * 14920531236542840053 ≤ (1313668160937500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4733137486011455189 rfl
  have hInt4 : (1313668160937500000 : Int) * 1099511627776 < ((96805763487 : Int)+1) * 14920531236542840053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187393750531384863 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P05AtanRatio) = N3.frac (96805763487) 1099511627776 := root129_rdn_cert (96805763487 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96805763487 : Int) * 1099511627776 = (96805763487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P05AtanRatio) = q11EdgeS001G036082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P05AtanUp_exact : rup q11EdgeS001G036082P05AtanRatio = q11EdgeS001G036082P05AtanUp := by
  have hBridge1 : q11EdgeS001G036082P05AtanRatio = N3.frac (1313668160937500000) (14920531236542840053) := rfl
  have hInt2 : 0 < (14920531236542840053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96805763488 : Int)-1) * 14920531236542840053 < (1313668160937500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4733137486011455188 rfl
  have hInt4 : (1313668160937500000 : Int) * 1099511627776 ≤ (96805763488 : Int) * 14920531236542840053 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10187393750531384864 rfl
  have hBridge5 : (rup q11EdgeS001G036082P05AtanRatio) = N3.frac (96805763488) 1099511627776 := root129_rup_cert (96805763488 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P05AtanUp = N3.frac (3025180109) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96805763488 : Int) * 34359738368 = (3025180109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P05AtanRatio) = q11EdgeS001G036082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P05AtanH0 : Rat := ((991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G036082P05AtanH1 : Rat := ((818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G036082P05AtanH2 : Rat := ((135298443072203486222874449043706912425272760146064656458069613300976054557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G036082P05AtanH3 : Rat := ((15980204533316584911044889672681461710201536682631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G036082P05AtanH4 : Rat := ((13213841813162212080175415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G036082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P05AtanP1 : Rat := ((9371355844300982399169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082P05AtanP2 : Rat := ((87822310360514178666877688191881527251890561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082P05AtanP3 : Rat := ((823014121457019264767576435289797108393918672576274360440805343809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082P05AtanP4 : Rat := ((7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082P05AtanP5 : Rat := ((72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082P05AtanP6 : Rat := ((677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082P05AtanH6_exact : hsum (-q11EdgeS001G036082P05AtanDown ^ 2) 6 0 = q11EdgeS001G036082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge8 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (-9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P05AtanH5_exact : hsum (-q11EdgeS001G036082P05AtanDown ^ 2) 5 1 = q11EdgeS001G036082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge8 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (-9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9371355844300982399169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH6)) = q11EdgeS001G036082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P05AtanDown ^ 2) 5 0 q11EdgeS001G036082P05AtanH6 q11EdgeS001G036082P05AtanH5 q11EdgeS001G036082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b5a52a3f015b487e : q11EdgeS001G036082P05AtanH4 = N3.frac (13213841813162212080175415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanH4_exact : hsum (-q11EdgeS001G036082P05AtanDown ^ 2) 4 2 = q11EdgeS001G036082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge8 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (-9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P05AtanH4 = N3.frac (13213841813162212080175415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5a52a3f015b487e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9371355844300982399169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9371355844300982399169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH5) = N3.frac (-9371355844300982399169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9371355844300982399169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13213841813162212080175415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH5)) = N3.frac (13213841813162212080175415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13213841813162212080175415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13213841813162212080175415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH5)) = q11EdgeS001G036082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P05AtanDown ^ 2) 4 1 q11EdgeS001G036082P05AtanH5 q11EdgeS001G036082P05AtanH4 q11EdgeS001G036082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed89ccbb5959e823 : q11EdgeS001G036082P05AtanH3 = N3.frac (15980204533316584911044889672681461710201536682631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanH3_exact : hsum (-q11EdgeS001G036082P05AtanDown ^ 2) 3 3 = q11EdgeS001G036082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge8 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (-9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P05AtanH3 = N3.frac (15980204533316584911044889672681461710201536682631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed89ccbb5959e823
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P05AtanH4 = N3.frac (13213841813162212080175415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5a52a3f015b487e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9371355844300982399169 : Int) * (13213841813162212080175415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13759068189049598456520498171093072287674470015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH4) = N3.frac (-13759068189049598456520498171093072287674470015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13759068189049598456520498171093072287674470015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15980204533316584911044889672681461710201536682631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH4)) = N3.frac (15980204533316584911044889672681461710201536682631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15980204533316584911044889672681461710201536682631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15980204533316584911044889672681461710201536682631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH4)) = q11EdgeS001G036082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P05AtanDown ^ 2) 3 2 q11EdgeS001G036082P05AtanH4 q11EdgeS001G036082P05AtanH3 q11EdgeS001G036082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a8c372adaf3dbaa : q11EdgeS001G036082P05AtanH2 = N3.frac (135298443072203486222874449043706912425272760146064656458069613300976054557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanH2_exact : hsum (-q11EdgeS001G036082P05AtanDown ^ 2) 2 4 = q11EdgeS001G036082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge8 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (-9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P05AtanH2 = N3.frac (135298443072203486222874449043706912425272760146064656458069613300976054557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a8c372adaf3dbaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P05AtanH3 = N3.frac (15980204533316584911044889672681461710201536682631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed89ccbb5959e823
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9371355844300982399169 : Int) * (15980204533316584911044889672681461710201536682631 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-149756183146421431007891702699562658688699982671600663458812839711133639 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH3) = N3.frac (-149756183146421431007891702699562658688699982671600663458812839711133639) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-149756183146421431007891702699562658688699982671600663458812839711133639 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135298443072203486222874449043706912425272760146064656458069613300976054557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH3)) = N3.frac (135298443072203486222874449043706912425272760146064656458069613300976054557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135298443072203486222874449043706912425272760146064656458069613300976054557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135298443072203486222874449043706912425272760146064656458069613300976054557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH3)) = q11EdgeS001G036082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P05AtanDown ^ 2) 2 3 q11EdgeS001G036082P05AtanH3 q11EdgeS001G036082P05AtanH2 q11EdgeS001G036082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7ff3dc25ed0aadf : q11EdgeS001G036082P05AtanH1 = N3.frac (818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanH1_exact : hsum (-q11EdgeS001G036082P05AtanDown ^ 2) 1 5 = q11EdgeS001G036082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge8 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (-9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P05AtanH1 = N3.frac (818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7ff3dc25ed0aadf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P05AtanH2 = N3.frac (135298443072203486222874449043706912425272760146064656458069613300976054557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a8c372adaf3dbaa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9371355844300982399169 : Int) * (135298443072203486222874449043706912425272760146064656458069613300976054557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1267929855209517904571610126902749574700420038331861283678168238741467641838548627697985695463133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH2) = N3.frac (-1267929855209517904571610126902749574700420038331861283678168238741467641838548627697985695463133) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1267929855209517904571610126902749574700420038331861283678168238741467641838548627697985695463133 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH2)) = N3.frac (818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH2)) = q11EdgeS001G036082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P05AtanDown ^ 2) 1 4 q11EdgeS001G036082P05AtanH2 q11EdgeS001G036082P05AtanH1 q11EdgeS001G036082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_529b105ff81d8b53 : q11EdgeS001G036082P05AtanH0 = N3.frac (991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanH0_exact : hsum (-q11EdgeS001G036082P05AtanDown ^ 2) 0 6 = q11EdgeS001G036082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge8 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (-9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P05AtanH0 = N3.frac (991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_529b105ff81d8b53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P05AtanH1 = N3.frac (818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7ff3dc25ed0aadf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9371355844300982399169 : Int) * (818551219263921828008368526494569315397939980992315732578576514295330191500030965875746446384192361 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2556978250836216237027384211222859309410469613477142929677572550995778635368966674897120189743936095352982641976727516003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH1) = N3.frac (-2556978250836216237027384211222859309410469613477142929677572550995778635368966674897120189743936095352982641976727516003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2556978250836216237027384211222859309410469613477142929677572550995778635368966674897120189743936095352982641976727516003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH1)) = N3.frac (991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P05AtanDown ^ 2)) * q11EdgeS001G036082P05AtanH1)) = q11EdgeS001G036082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P05AtanDown ^ 2) 0 5 q11EdgeS001G036082P05AtanH1 q11EdgeS001G036082P05AtanH0 q11EdgeS001G036082P05AtanH1_exact hBridge33
theorem q11EdgeS001G036082P05AtanP0_exact : (q11EdgeS001G036082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be10044fa22e4f20 : q11EdgeS001G036082P05AtanP1 = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanP1_exact : (q11EdgeS001G036082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P05AtanP1 = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be10044fa22e4f20
  have hBridge2 : q11EdgeS001G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge10 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9371355844300982399169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P05AtanP0 * (q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9371355844300982399169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9371355844300982399169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P05AtanP0 * (q11EdgeS001G036082P05AtanDown ^ 2)) = q11EdgeS001G036082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05AtanDown ^ 2) 0 q11EdgeS001G036082P05AtanP0 q11EdgeS001G036082P05AtanP1 q11EdgeS001G036082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f7b95adc36a9f83 : q11EdgeS001G036082P05AtanP2 = N3.frac (87822310360514178666877688191881527251890561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanP2_exact : (q11EdgeS001G036082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P05AtanP2 = N3.frac (87822310360514178666877688191881527251890561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f7b95adc36a9f83
  have hBridge2 : q11EdgeS001G036082P05AtanP1 = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be10044fa22e4f20
  have hBridge3 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge10 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9371355844300982399169 : Int) * (9371355844300982399169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (87822310360514178666877688191881527251890561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P05AtanP1 * (q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (87822310360514178666877688191881527251890561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87822310360514178666877688191881527251890561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (87822310360514178666877688191881527251890561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P05AtanP1 * (q11EdgeS001G036082P05AtanDown ^ 2)) = q11EdgeS001G036082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05AtanDown ^ 2) 1 q11EdgeS001G036082P05AtanP1 q11EdgeS001G036082P05AtanP2 q11EdgeS001G036082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b1b09673dc66686 : q11EdgeS001G036082P05AtanP3 = N3.frac (823014121457019264767576435289797108393918672576274360440805343809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanP3_exact : (q11EdgeS001G036082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P05AtanP3 = N3.frac (823014121457019264767576435289797108393918672576274360440805343809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b1b09673dc66686
  have hBridge2 : q11EdgeS001G036082P05AtanP2 = N3.frac (87822310360514178666877688191881527251890561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f7b95adc36a9f83
  have hBridge3 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge10 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87822310360514178666877688191881527251890561 : Int) * (9371355844300982399169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (823014121457019264767576435289797108393918672576274360440805343809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P05AtanP2 * (q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (823014121457019264767576435289797108393918672576274360440805343809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (823014121457019264767576435289797108393918672576274360440805343809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (823014121457019264767576435289797108393918672576274360440805343809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P05AtanP2 * (q11EdgeS001G036082P05AtanDown ^ 2)) = q11EdgeS001G036082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05AtanDown ^ 2) 2 q11EdgeS001G036082P05AtanP2 q11EdgeS001G036082P05AtanP3 q11EdgeS001G036082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31d1ae6eef1196ee : q11EdgeS001G036082P05AtanP4 = N3.frac (7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanP4_exact : (q11EdgeS001G036082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P05AtanP4 = N3.frac (7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31d1ae6eef1196ee
  have hBridge2 : q11EdgeS001G036082P05AtanP3 = N3.frac (823014121457019264767576435289797108393918672576274360440805343809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b1b09673dc66686
  have hBridge3 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge10 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (823014121457019264767576435289797108393918672576274360440805343809 : Int) * (9371355844300982399169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P05AtanP3 * (q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P05AtanP3 * (q11EdgeS001G036082P05AtanDown ^ 2)) = q11EdgeS001G036082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05AtanDown ^ 2) 3 q11EdgeS001G036082P05AtanP3 q11EdgeS001G036082P05AtanP4 q11EdgeS001G036082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8c0039a37d4fcbda : q11EdgeS001G036082P05AtanP5 = N3.frac (72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanP5_exact : (q11EdgeS001G036082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P05AtanP5 = N3.frac (72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c0039a37d4fcbda
  have hBridge2 : q11EdgeS001G036082P05AtanP4 = N3.frac (7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31d1ae6eef1196ee
  have hBridge3 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge10 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7712758197058476046526311148794925553976763017780031653865778397923956026582148720894721 : Int) * (9371355844300982399169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P05AtanP4 * (q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P05AtanP4 * (q11EdgeS001G036082P05AtanDown ^ 2)) = q11EdgeS001G036082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05AtanDown ^ 2) 4 q11EdgeS001G036082P05AtanP4 q11EdgeS001G036082P05AtanP5 q11EdgeS001G036082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f163c0a8e6173295 : q11EdgeS001G036082P05AtanP6 = N3.frac (677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanP6_exact : (q11EdgeS001G036082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P05AtanP6 = N3.frac (677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f163c0a8e6173295
  have hBridge2 : q11EdgeS001G036082P05AtanP5 = N3.frac (72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c0039a37d4fcbda
  have hBridge3 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96805763487 : Int) * (96805763487 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9371355844300982399169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P05AtanDown ^ 2) = (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanDown) := pow_two q11EdgeS001G036082P05AtanDown
  have hBridge10 : (q11EdgeS001G036082P05AtanDown ^ 2) = N3.frac (9371355844300982399169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72279001605684257574709392883092086345852764783284648087928034112474907733022484215334220013181581686846886849 : Int) * (9371355844300982399169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P05AtanP5 * (q11EdgeS001G036082P05AtanDown ^ 2)) = N3.frac (677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P05AtanP5 * (q11EdgeS001G036082P05AtanDown ^ 2)) = q11EdgeS001G036082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P05AtanDown ^ 2) 5 q11EdgeS001G036082P05AtanP5 q11EdgeS001G036082P05AtanP6 q11EdgeS001G036082P05AtanP5_exact hBridge19
def q11EdgeS001G036082P05AtanSeries : QI := ⟨((1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Rat) / (5005 * 2 ^ 520)), ((1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G036082P05AtanShifted : QI := ⟨((1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Rat) / (5005 * 2 ^ 520)), ((1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G036082P05AtanPositive : QI := ⟨((485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173 : Rat) / (95462799072265625 * 2 ^ 520)), ((485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G036082P05AtanValue : QI := ⟨((1630552045437 : Rat) / 1099511627776), ((1630552045439 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_366877aee9d88c26 : q11EdgeS001G036082P05AtanSeries.lo = N3.frac (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e154fd59b9f853fa : q11EdgeS001G036082P05AtanSeries.hi = N3.frac (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanSeries_exact : atser q11EdgeS001G036082P05AtanRatio = q11EdgeS001G036082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P05AtanRatio q11EdgeS001G036082P05AtanDown q11EdgeS001G036082P05AtanUp q11EdgeS001G036082P05AtanH0 q11EdgeS001G036082P05AtanP6 q11EdgeS001G036082P05AtanSeries
    q11EdgeS001G036082P05AtanDown_exact q11EdgeS001G036082P05AtanUp_exact q11EdgeS001G036082P05AtanH0_exact q11EdgeS001G036082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P05AtanDown = N3.frac (96805763487) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P05AtanUp = N3.frac (3025180109) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G036082P05AtanH0 = N3.frac (991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_529b105ff81d8b53
  have hBridge7 : q11EdgeS001G036082P05AtanP6 = N3.frac (677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f163c0a8e6173295
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (96805763487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96805763487 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (96805763487 : Int) * (991609224812623590780501497009936712307526260625773909510126279717153555841114893257516340823109129007469738567531057433757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (95993488088738251221053901650793371060480749196180189700372624665801972383616015707080377874759585246687686568078133723459293311830659 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanH0) = N3.frac (95993488088738251221053901650793371060480749196180189700372624665801972383616015707080377874759585246687686568078133723459293311830659) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (96805763487 : Int) * (677352244117669258154372986749387626495272382498924451811992654061123528060607420556567115360662698532948638266532225610570694628481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (65571601141443777202582977490043003512585632983833878513992889459222534298926169755956178074246157897763807752748636300120630831298033020073247 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanP6) = N3.frac (65571601141443777202582977490043003512585632983833878513992889459222534298926169755956178074246157897763807752748636300120630831298033020073247) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (65571601141443777202582977490043003512585632983833878513992889459222534298926169755956178074246157897763807752748636300120630831298033020073247 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (65571601141443777202582977490043003512585632983833878513992889459222534298926169755956178074246157897763807752748636300120630831298033020073247 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanP6) / (13 : Rat)) = N3.frac (65571601141443777202582977490043003512585632983833878513992889459222534298926169755956178074246157897763807752748636300120630831298033020073247) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((95993488088738251221053901650793371060480749196180189700372624665801972383616015707080377874759585246687686568078133723459293311830659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (65571601141443777202582977490043003512585632983833878513992889459222534298926169755956178074246157897763807752748636300120630831298033020073247 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanH0) - ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanP6) / (13 : Rat))) = N3.frac (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((95993488088738251221053901650793371060480749196180189700372624665801972383616015707080377874759585246687686568078133723459293311830659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (65571601141443777202582977490043003512585632983833878513992889459222534298926169755956178074246157897763807752748636300120630831298033020073247 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1508637081449510679203892108538321525444130553853269607838598011909769127707515664374523470272729193885986734863595711677261766088671032519604722419385643049887 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanH0) + ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanP6) / (13 : Rat))) = N3.frac (1508637081449510679203892108538321525444130553853269607838598011909769127707515664374523470272729193885986734863595711677261766088671032519604722419385643049887) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3025180109 : Int) * 1099511627776 - (96805763487 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082P05AtanUp - q11EdgeS001G036082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1508637081449510679203892108538321525444130553853269607838598011909769127707515664374523470272729193885986734863595711677261766088671032519604722419385643049887 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanH0) + ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P05AtanUp - q11EdgeS001G036082P05AtanDown)) = N3.frac (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P05AtanSeries.lo = N3.frac (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_366877aee9d88c26
  have hBridge52 : q11EdgeS001G036082P05AtanSeries.hi = N3.frac (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e154fd59b9f853fa
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanH0) - ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanP6) / (13 : Rat))) = q11EdgeS001G036082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanH0) + ((q11EdgeS001G036082P05AtanDown * q11EdgeS001G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P05AtanUp - q11EdgeS001G036082P05AtanDown)) = q11EdgeS001G036082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1ebf9923c729da43 : q11EdgeS001G036082P05AtanShifted.lo = N3.frac (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e0330752eabf6e9 : q11EdgeS001G036082P05AtanShifted.hi = N3.frac (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanShifted_exact : atanS q11EdgeS001G036082P05AtanReduced = q11EdgeS001G036082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P05AtanReduced q11EdgeS001G036082P05AtanRatio q11EdgeS001G036082P05AtanIndex q11EdgeS001G036082P05AtanSeries q11EdgeS001G036082P05AtanShifted
    q11EdgeS001G036082P05AtanIndex_exact q11EdgeS001G036082P05AtanRatio_exact q11EdgeS001G036082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P05AtanSeries.lo = N3.frac (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_366877aee9d88c26
  have hBridge5 : q11EdgeS001G036082P05AtanSeries.hi = N3.frac (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e154fd59b9f853fa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P05AtanSeries.lo) = N3.frac (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P05AtanSeries.hi) = N3.frac (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P05AtanShifted.lo = N3.frac (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ebf9923c729da43
  have hBridge17 : q11EdgeS001G036082P05AtanShifted.hi = N3.frac (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e0330752eabf6e9
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P05AtanSeries.lo) = q11EdgeS001G036082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P05AtanSeries.hi) = q11EdgeS001G036082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_be0e8867b72ab09f : q11EdgeS001G036082P05AtanPositive.lo = N3.frac (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21bd1a65dff42e3b : q11EdgeS001G036082P05AtanPositive.hi = N3.frac (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P05AtanPositive_exact : atanP q11EdgeS001G036082P05AtanMagnitude = q11EdgeS001G036082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P05AtanMagnitude q11EdgeS001G036082P05AtanReduced q11EdgeS001G036082P05AtanShifted q11EdgeS001G036082P05AtanPositive
    q11EdgeS001G036082P05AtanReduced_exact q11EdgeS001G036082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P05AtanMagnitude = N3.frac (14920531236542840053) (1313668160937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1313668160937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313668160937499999 rfl
  have hInt7 : (1 : Int) * 1313668160937500000 < (14920531236542840053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13606863075605340052 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P05AtanShifted.lo = N3.frac (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ebf9923c729da43
  have hBridge24 : q11EdgeS001G036082P05AtanShifted.hi = N3.frac (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e0330752eabf6e9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1508637081465135030698223649656386419579245351213541341542636192519819208290440649927316397201431325931819512179250645467524406236262749637879560287343625380767 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P05AtanShifted.hi) = N3.frac (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1508637081449460189071013196829875536551463220740564916901200459823313353182632063023113297122017107628869565322014433545292149638719939633864622933960186649697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P05AtanShifted.lo) = N3.frac (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P05AtanPositive.lo = N3.frac (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be0e8867b72ab09f
  have hBridge46 : q11EdgeS001G036082P05AtanPositive.hi = N3.frac (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21bd1a65dff42e3b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P05AtanShifted.hi) = q11EdgeS001G036082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P05AtanShifted.lo) = q11EdgeS001G036082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P05AtanValue_exact : atanI q11EdgeS001G036082P05AtanArgument = q11EdgeS001G036082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P05AtanArgument q11EdgeS001G036082P05AtanMagnitude q11EdgeS001G036082P05AtanPositive q11EdgeS001G036082P05AtanValue
    q11EdgeS001G036082P05AtanMagnitude_exact q11EdgeS001G036082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P05AtanArgument = N3.frac (14920531236542840053) (1313668160937500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1313668160937500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313668160937499999 rfl
  have hInt7 : (0 : Int) * 1313668160937500000 ≤ (14920531236542840053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14920531236542840053 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P05AtanPositive.lo = N3.frac (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be0e8867b72ab09f
  have hBridge10 : q11EdgeS001G036082P05AtanPositive.hi = N3.frac (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21bd1a65dff42e3b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1630552045437 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 128737362738926863637333623346313846232777870489406530381389399823467701744286740329114584286948749726325790216374635872901864653088935315769520202234361848901416527748661248 rfl
  have hInt13 : (485922208551694499147519731887008672814939628732666367742228331411260581919457777556337501371893753181751168114051802431817129860290263854122323789546518979125733761110406173 : Int) * 1099511627776 < ((1630552045437 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 198929037111476937550986665306128828904107998319504255045888066122955291275821182614700751954874256404477966864794127235120782727154192528868665409462175751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P05AtanPositive.lo) = N3.frac (1630552045437) 1099511627776 := root129_rdn_cert (1630552045437 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1630552045439 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 129796219371764701444338680006004294429993686868284768081625824281097176431191982063599858745550503826986295389366419263041974535577736204979105203425960127319828135344603135 rfl
  have hInt17 : (485922208551993473026630187086229237410858153746046081893086629558262782313951964166316410085457240991030294745998607661793510717640207286743410410415772008696786932821232611 : Int) * 1099511627776 ≤ (1630552045439 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 197870180478639099743981608646438380706892181940626017345651641665325816588915940880215477496272502303817461691802343844980672844665391639659080408270577472680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G036082P05AtanPositive.hi) = N3.frac (1630552045439) 1099511627776 := root129_rup_cert (1630552045439 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P05AtanValue.lo = N3.frac (1630552045437) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082P05AtanValue.hi = N3.frac (1630552045439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630552045437 : Int) * 1099511627776 = (1630552045437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P05AtanPositive.lo) = q11EdgeS001G036082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630552045439 : Int) * 1099511627776 = (1630552045439 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P05AtanPositive.hi) = q11EdgeS001G036082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P05 : EV := ⟨⟨((-745230798071 : Rat) / 1099511627776), ((-186307699517 : Rat) / 274877906944)⟩, ⟨((116626815913 : Rat) / 274877906944), ((466507263653 : Rat) / 1099511627776)⟩, ⟨((1630552045437 : Rat) / 1099511627776), ((1630552045439 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082P05AtU_exact : edge q11EdgeS001G036082P05U q11EdgeS001G036082Y = q11EdgeS001G036082P05 := by
  refine q11Edge082_exact q11EdgeS001G036082P05U q11EdgeS001G036082Y q11EdgeS001G036082P05LogArgument q11EdgeS001G036082P05AtanArgument q11EdgeS001G036082P05LogValue q11EdgeS001G036082P05AtanValue q11EdgeS001G036082P05
    q11EdgeS001G036082P05LogArgument_exact q11EdgeS001G036082P05AtanArgument_exact q11EdgeS001G036082P05LogValue_exact q11EdgeS001G036082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P05U = N3.frac (14920531236542840053) (9799322706259422500) := rfl
  have hBridge5 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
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
  have hInt17 : 0 < (9799322706259422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9799322706259422499 rfl
  have hInt18 : (0 : Int) * 9799322706259422500 ≤ (14920531236542840053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14920531236542840053 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P05LogValue.lo = N3.frac (116626815913) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G036082P05LogValue.hi = N3.frac (466507263653) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (116626815913 : Int) * (274877906944 : Int) = (116626815913 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.lo) = N3.frac (116626815913) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (466507263653 : Int) * (1099511627776 : Int) = (466507263653 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.hi) = N3.frac (466507263653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P05AtanValue.lo = N3.frac (1630552045437) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082P05AtanValue.hi = N3.frac (1630552045439) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((116626815913 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158251091031 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.lo) - (1 : Rat)) = N3.frac (-158251091031) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2693617314965403784278179840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14920531236542840053 : Int) * (-158251091031 : Int) * (2693617314965403784278179840000 : Int) = (-2361190346945019974958575864643 : Int) * 9799322706259422500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2361190346945019974958575864643) (2693617314965403784278179840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1630552045437 : Int) * (538723462993080756855635968 : Int) = (107100215342105136425859375 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P05AtanValue.lo) = N3.frac (107100215342105136425859375) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2693617314965403784278179840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2693617314965403784278179840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2361190346945019974958575864643 : Int) * 538723462993080756855635968 + (107100215342105136425859375 : Int) * 2693617314965403784278179840000) * (2693617314965403784278179840000 : Int) = (-1825689270234494292829278989643 : Int) * 2693617314965403784278179840000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P05AtanValue.lo)) = N3.frac (-1825689270234494292829278989643) (2693617314965403784278179840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((466507263653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-633004364123 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.hi) - (1 : Rat)) = N3.frac (-633004364123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9799322706259422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14920531236542840053 : Int) * (-633004364123 : Int) * (10774469259861615137112719360000 : Int) = (-9444761387765159368597760618519 : Int) * 9799322706259422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.hi) - (1 : Rat))) = N3.frac (-9444761387765159368597760618519) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1630552045439 : Int) * (538723462993080756855635968 : Int) = (107100215342236503241953125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P05AtanValue.hi) = N3.frac (107100215342236503241953125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9444761387765159368597760618519 : Int) * 538723462993080756855635968 + (107100215342236503241953125 : Int) * 10774469259861615137112719360000) * (10774469259861615137112719360000 : Int) = (-7302757080920429303758698118519 : Int) * 10774469259861615137112719360000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P05AtanValue.hi)) = N3.frac (-7302757080920429303758698118519) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2693617314965403784278179840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-745230798071 : Int) * 2693617314965403784278179840000 ≤ (-1825689270234494292829278989643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 825668779488938459651513516032 rfl
  have hInt80 : (-1825689270234494292829278989643 : Int) * 1099511627776 < ((-745230798071 : Int)+1) * 2693617314965403784278179840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1867948535476465324626666323967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P05AtanValue.lo))) = N3.frac (-745230798071) 1099511627776 := root129_rdn_cert (-745230798071 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10774469259861615137112719360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-745230798068 : Int)-1) * 10774469259861615137112719360000 < (-7302757080920429303758698118519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047821021386185652212655456255 rfl
  have hInt84 : (-7302757080920429303758698118519 : Int) * 1099511627776 ≤ (-745230798068 : Int) * 10774469259861615137112719360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9726648238475429484900063903744 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P05AtanValue.hi))) = N3.frac (-745230798068) 1099511627776 := root129_rup_cert (-745230798068 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P05.g.lo = N3.frac (-745230798071) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-745230798071 : Int) * 1099511627776 = (-745230798071 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P05AtanValue.lo))) = q11EdgeS001G036082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P05.g.hi = N3.frac (-186307699517) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-745230798068 : Int) * 274877906944 = (-186307699517 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P05AtanValue.hi))) = q11EdgeS001G036082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P05.l.lo = N3.frac (116626815913) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116626815913 : Int) * 274877906944 = (116626815913 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.lo) = q11EdgeS001G036082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P05.l.hi = N3.frac (466507263653) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (466507263653 : Int) * 1099511627776 = (466507263653 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P05LogValue.hi) = q11EdgeS001G036082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P05.a.lo = N3.frac (1630552045437) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1630552045437 : Int) * 1099511627776 = (1630552045437 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082P05AtanValue.lo = q11EdgeS001G036082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P05.a.hi = N3.frac (1630552045439) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1630552045439 : Int) * 1099511627776 = (1630552045439 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082P05AtanValue.hi = q11EdgeS001G036082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P05_exact : edge (q11EdgeS001G036082X - pinnedEdge 5) q11EdgeS001G036082Y = q11EdgeS001G036082P05 := by
  rw [q11EdgeS001G036082P05U_exact]
  exact q11EdgeS001G036082P05AtU_exact

end Li2Lean.P0.Q11Data
end
