/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G007.Coordinates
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
def q11EdgeS003G007082P06U : Rat := ((6976649876349328783041 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082P06LogArgument : Rat := ((49935430940377089160816977704492906049207681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082P06AtanArgument : Rat := ((2325549958783109594347 : Rat) / 374431041450000000000)
theorem q11EdgeS003G007082P06U_exact : q11EdgeS003G007082X - pinnedEdge 6 = q11EdgeS003G007082P06U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (32 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (6976649876349328783041 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 6) = N3.frac (6976649876349328783041) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P06U = N3.frac (6976649876349328783041) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6976649876349328783041 : Int) * 5048122173231326045000 = (6976649876349328783041 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 6) = q11EdgeS003G007082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P06LogArgument_exact : q11EdgeS003G007082P06U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P06LogArgument := by
  have hBridge1 : q11EdgeS003G007082P06U = N3.frac (6976649876349328783041) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6976649876349328783041 : Int) * (6976649876349328783041 : Int) * (25483537475869766202967303309095342025000000 : Int) = (48673643497165104597894477704492906049207681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082P06U * q11EdgeS003G007082P06U) = N3.frac (48673643497165104597894477704492906049207681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06U ^ 2) = (q11EdgeS003G007082P06U * q11EdgeS003G007082P06U) := pow_two q11EdgeS003G007082P06U
  have hBridge8 : (q11EdgeS003G007082P06U ^ 2) = N3.frac (48673643497165104597894477704492906049207681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt10 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224658624870000000 : Int) * (224658624870000000 : Int) * (1019341499034790648118692132363813681 : Int) = (50471497728479382516900000000000000 : Int) * 1009624434646265209 * 1009624434646265209 := rfl
  have hBridge14 : (q11EdgeS003G007082Y * q11EdgeS003G007082Y) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G007082Y ^ 2) = (q11EdgeS003G007082Y * q11EdgeS003G007082Y) := pow_two q11EdgeS003G007082Y
  have hBridge16 : (q11EdgeS003G007082Y ^ 2) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := hBridge15.trans hBridge14
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48673643497165104597894477704492906049207681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (49935430940377089160816977704492906049207681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P06U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (49935430940377089160816977704492906049207681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P06LogArgument = N3.frac (49935430940377089160816977704492906049207681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49935430940377089160816977704492906049207681 : Int) * 25483537475869766202967303309095342025000000 = (49935430940377089160816977704492906049207681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082P06U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P06AtanArgument_exact : q11EdgeS003G007082P06U / q11EdgeS003G007082Y = q11EdgeS003G007082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P06U = N3.frac (6976649876349328783041) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6976649876349328783041 : Int) * 1009624434646265209 * (374431041450000000000 : Int) = (2325549958783109594347 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P06U / q11EdgeS003G007082Y) = N3.frac (2325549958783109594347) (374431041450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P06AtanArgument = N3.frac (2325549958783109594347) (374431041450000000000) := rfl
  have hInt10 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2325549958783109594347 : Int) * 374431041450000000000 = (2325549958783109594347 : Int) * 374431041450000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P06U / q11EdgeS003G007082Y) = q11EdgeS003G007082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P06LogK : Int := 1
def q11EdgeS003G007082P06LogDown : Rat := ((538627996691 : Rat) / 549755813888)
def q11EdgeS003G007082P06LogUp : Rat := ((1077255993383 : Rat) / 1099511627776)
def q11EdgeS003G007082P06LogY : Rat := ((-11127817197 : Rat) / 1088383810579)
theorem q11EdgeS003G007082P06LogK_exact : logRed q11EdgeS003G007082P06LogArgument = q11EdgeS003G007082P06LogK := by
  have hBridge1 : q11EdgeS003G007082P06LogArgument = N3.frac (49935430940377089160816977704492906049207681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11728141517865342794940039168675138096097279 : Int) * 49935430940377089160816977704492906049207681 + (22981495460702149961372436138163263929975050 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P06LogArgument.num = (49935430940377089160816977704492906049207681 : Int) ∧ q11EdgeS003G007082P06LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (-11728141517865342794940039168675138096097279) (22981495460702149961372436138163263929975050) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49935430940377089160816977704492906049207681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49935430940377089160816977704492906049207681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49935430940377089160816977704492906049207681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50967074951739532405934606618190684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49935430940377089160816977704492906049207681 : Int) * 1 * (50967074951739532405934606618190684050000000 : Int) = (49935430940377089160816977704492906049207681 : Int) * 25483537475869766202967303309095342025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P06LogArgument / pow2z (1 : Int)) = N3.frac (49935430940377089160816977704492906049207681) (50967074951739532405934606618190684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50967074951739532405934606618190684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50967074951739532405934606618190684049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49935430940377089160816977704492906049207681 : Int) * 3 ≤ (4 : Int) * 50967074951739532405934606618190684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54062006985826862141287493359284018052376957 rfl
  have hBridge42 : (q11EdgeS003G007082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50967074951739532405934606618190684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50967074951739532405934606618190684049999999 rfl
  have hInt45 : (2 : Int) * 50967074951739532405934606618190684050000000 ≤ (49935430940377089160816977704492906049207681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47872142917652202670581719877097350047623043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49935430940377089160816977704492906049207681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G007082P06LogDown_exact : rdn (q11EdgeS003G007082P06LogArgument / pow2z q11EdgeS003G007082P06LogK) = q11EdgeS003G007082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogArgument = N3.frac (49935430940377089160816977704492906049207681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50967074951739532405934606618190684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49935430940377089160816977704492906049207681 : Int) * 1 * (50967074951739532405934606618190684050000000 : Int) = (49935430940377089160816977704492906049207681 : Int) * 25483537475869766202967303309095342025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P06LogArgument / pow2z q11EdgeS003G007082P06LogK) = N3.frac (49935430940377089160816977704492906049207681) (50967074951739532405934606618190684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50967074951739532405934606618190684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1077255993382 : Int) * 50967074951739532405934606618190684050000000 ≤ (49935430940377089160816977704492906049207681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39028015591295869273298101028121534292147456 rfl
  have hInt18 : (49935430940377089160816977704492906049207681 : Int) * 1099511627776 < ((1077255993382 : Int)+1) * 50967074951739532405934606618190684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11939059360443663132636505590069149757852543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P06LogArgument / pow2z q11EdgeS003G007082P06LogK)) = N3.frac (1077255993382) 1099511627776 := root129_rdn_cert (1077255993382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P06LogDown = N3.frac (538627996691) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077255993382 : Int) * 549755813888 = (538627996691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P06LogArgument / pow2z q11EdgeS003G007082P06LogK)) = q11EdgeS003G007082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P06LogUp_exact : rup (q11EdgeS003G007082P06LogArgument / pow2z q11EdgeS003G007082P06LogK) = q11EdgeS003G007082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G007082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogArgument = N3.frac (49935430940377089160816977704492906049207681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50967074951739532405934606618190684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49935430940377089160816977704492906049207681 : Int) * 1 * (50967074951739532405934606618190684050000000 : Int) = (49935430940377089160816977704492906049207681 : Int) * 25483537475869766202967303309095342025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P06LogArgument / pow2z q11EdgeS003G007082P06LogK) = N3.frac (49935430940377089160816977704492906049207681) (50967074951739532405934606618190684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50967074951739532405934606618190684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1077255993383 : Int)-1) * 50967074951739532405934606618190684050000000 < (49935430940377089160816977704492906049207681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39028015591295869273298101028121534292147455 rfl
  have hInt18 : (49935430940377089160816977704492906049207681 : Int) * 1099511627776 ≤ (1077255993383 : Int) * 50967074951739532405934606618190684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11939059360443663132636505590069149757852544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P06LogArgument / pow2z q11EdgeS003G007082P06LogK)) = N3.frac (1077255993383) 1099511627776 := root129_rup_cert (1077255993383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P06LogUp = N3.frac (1077255993383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077255993383 : Int) * 1099511627776 = (1077255993383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P06LogArgument / pow2z q11EdgeS003G007082P06LogK)) = q11EdgeS003G007082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P06LogY_exact : logCoordinate q11EdgeS003G007082P06LogDown = q11EdgeS003G007082P06LogY := by
  have hBridge1 : q11EdgeS003G007082P06LogDown = N3.frac (538627996691) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((538627996691 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-11127817197 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P06LogDown - (1 : Rat)) = N3.frac (-11127817197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((538627996691 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1088383810579 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P06LogDown + (1 : Rat)) = N3.frac (1088383810579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11127817197 : Int) * 549755813888 * (1088383810579 : Int) = (-11127817197 : Int) * 549755813888 * (1088383810579 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P06LogDown - (1 : Rat)) / (q11EdgeS003G007082P06LogDown + (1 : Rat))) = N3.frac (-11127817197) (1088383810579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P06LogDown = ((q11EdgeS003G007082P06LogDown - (1 : Rat)) / (q11EdgeS003G007082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P06LogDown = N3.frac (-11127817197) (1088383810579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt23 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11127817197 : Int) * 1088383810579 = (-11127817197 : Int) * 1088383810579 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P06LogDown = q11EdgeS003G007082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P06LogH0 : Rat := ((128291698327037020876894392680453526647391154856718619146163621372811835262404318245099401079643033207302581978959653512756 : Rat) / 128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055)
def q11EdgeS003G007082P06LogH1 : Rat := ((108304503262646510014100831009352952117059357042233053013089311069980599432342164587559091046642167 : Rat) / 324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565)
def q11EdgeS003G007082P06LogH2 : Rat := ((18285951048363615008199669518490377282539217191200244625639389356095716256 : Rat) / 91422928425418782654417227956489854505984472005956670322088479604134838655)
def q11EdgeS003G007082P06LogH3 : Rat := ((15436764870823318505983948778183781016356104226215 : Rat) / 108048568574992813620735737748168217694554948382237)
def q11EdgeS003G007082P06LogH4 : Rat := ((13031486965275238715898932 : Rat) / 117273352593915990679208859)
def q11EdgeS003G007082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P06LogP1 : Rat := ((123828315569848936809 : Rat) / 1184579319130464552315241)
def q11EdgeS003G007082P06LogP2 : Rat := ((15333451736866092623927704452347675102481 : Rat) / 1403228163311594982087477113612574255773440888081)
def q11EdgeS003G007082P06LogP3 : Rat := ((1898715500447702800120153635499529857957972810686757968123129 : Rat) / 1662235062280341502807585962845270081926990400108303096765245083711542521)
def q11EdgeS003G007082P06LogP4 : Rat := ((235114742166801792592552226379912752246268323139856825980289237867709173852355361 : Rat) / 1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561)
def q11EdgeS003G007082P06LogP5 : Rat := ((29113862488154400767589386186824363892067036274001010581370104435141771297398198046027160206301383049 : Rat) / 2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201)
def q11EdgeS003G007082P06LogP6 : Rat := ((3605120551640370492163512937444041406136277376765553298683343111962945320775016619083231397022351135025588667698904750641 : Rat) / 2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441)
theorem q11EdgeS003G007082P06LogH6_exact : hsum (q11EdgeS003G007082P06LogY ^ 2) 6 0 = q11EdgeS003G007082P06LogH6 := by
  have hBridge1 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt2 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge6 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge8 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P06LogH5_exact : hsum (q11EdgeS003G007082P06LogY ^ 2) 5 1 = q11EdgeS003G007082P06LogH5 := by
  have hBridge1 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt2 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge6 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge8 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123828315569848936809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1184579319130464552315241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH6)) = q11EdgeS003G007082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 5 0 q11EdgeS003G007082P06LogH6 q11EdgeS003G007082P06LogH5 q11EdgeS003G007082P06LogH6_exact hBridge32
theorem q11EdgeS003G007082P06LogH4_exact : hsum (q11EdgeS003G007082P06LogY ^ 2) 4 2 = q11EdgeS003G007082P06LogH4 := by
  have hBridge1 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt2 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge6 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge8 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogH4 = N3.frac (13031486965275238715898932) (117273352593915990679208859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13030372510435110075467651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123828315569848936809 : Int) * (1 : Int) * (13030372510435110075467651 : Int) = (123828315569848936809 : Int) * 1184579319130464552315241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH5) = N3.frac (123828315569848936809) (13030372510435110075467651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13030372510435110075467651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117273352593915990679208859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13030372510435110075467651 + (123828315569848936809 : Int) * 9) * (117273352593915990679208859 : Int) = (13031486965275238715898932 : Int) * 9 * 13030372510435110075467651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH5)) = N3.frac (13031486965275238715898932) (117273352593915990679208859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117273352593915990679208859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117273352593915990679208859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13031486965275238715898932 : Int) * 117273352593915990679208859 = (13031486965275238715898932 : Int) * 117273352593915990679208859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH5)) = q11EdgeS003G007082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 4 1 q11EdgeS003G007082P06LogH5 q11EdgeS003G007082P06LogH4 q11EdgeS003G007082P06LogH5_exact hBridge32
theorem q11EdgeS003G007082P06LogH3_exact : hsum (q11EdgeS003G007082P06LogY ^ 2) 3 3 = q11EdgeS003G007082P06LogH3 := by
  have hBridge1 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt2 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge6 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge8 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogH3 = N3.frac (15436764870823318505983948778183781016356104226215) (108048568574992813620735737748168217694554948382237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P06LogH4 = N3.frac (13031486965275238715898932) (117273352593915990679208859) := rfl
  have hInt19 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117273352593915990679208859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15435509796427544802962248249738316813507849768891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123828315569848936809 : Int) * (13031486965275238715898932 : Int) * (15435509796427544802962248249738316813507849768891 : Int) = (179296342253386145957218349352028978322065332 : Int) * 1184579319130464552315241 * 117273352593915990679208859 := rfl
  have hBridge23 : ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH4) = N3.frac (179296342253386145957218349352028978322065332) (15435509796427544802962248249738316813507849768891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15435509796427544802962248249738316813507849768891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108048568574992813620735737748168217694554948382237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15435509796427544802962248249738316813507849768891 + (179296342253386145957218349352028978322065332 : Int) * 7) * (108048568574992813620735737748168217694554948382237 : Int) = (15436764870823318505983948778183781016356104226215 : Int) * 7 * 15435509796427544802962248249738316813507849768891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH4)) = N3.frac (15436764870823318505983948778183781016356104226215) (108048568574992813620735737748168217694554948382237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108048568574992813620735737748168217694554948382237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108048568574992813620735737748168217694554948382237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15436764870823318505983948778183781016356104226215 : Int) * 108048568574992813620735737748168217694554948382237 = (15436764870823318505983948778183781016356104226215 : Int) * 108048568574992813620735737748168217694554948382237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH4)) = q11EdgeS003G007082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 3 2 q11EdgeS003G007082P06LogH4 q11EdgeS003G007082P06LogH3 q11EdgeS003G007082P06LogH4_exact hBridge32
theorem q11EdgeS003G007082P06LogH2_exact : hsum (q11EdgeS003G007082P06LogY ^ 2) 2 4 = q11EdgeS003G007082P06LogH2 := by
  have hBridge1 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt2 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge6 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge8 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogH2 = N3.frac (18285951048363615008199669518490377282539217191200244625639389356095716256) (91422928425418782654417227956489854505984472005956670322088479604134838655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P06LogH3 = N3.frac (15436764870823318505983948778183781016356104226215) (108048568574992813620735737748168217694554948382237) := rfl
  have hInt19 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108048568574992813620735737748168217694554948382237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18284585685083756530883445591297970901196894401191334064417695920826967731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123828315569848936809 : Int) * (15436764870823318505983948778183781016356104226215 : Int) * (18284585685083756530883445591297970901196894401191334064417695920826967731 : Int) = (273072655971695463244785438481276268464558001782112244338687053749705 : Int) * 1184579319130464552315241 * 108048568574992813620735737748168217694554948382237 := rfl
  have hBridge23 : ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH3) = N3.frac (273072655971695463244785438481276268464558001782112244338687053749705) (18284585685083756530883445591297970901196894401191334064417695920826967731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18284585685083756530883445591297970901196894401191334064417695920826967731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91422928425418782654417227956489854505984472005956670322088479604134838655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18284585685083756530883445591297970901196894401191334064417695920826967731 + (273072655971695463244785438481276268464558001782112244338687053749705 : Int) * 5) * (91422928425418782654417227956489854505984472005956670322088479604134838655 : Int) = (18285951048363615008199669518490377282539217191200244625639389356095716256 : Int) * 5 * 18284585685083756530883445591297970901196894401191334064417695920826967731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH3)) = N3.frac (18285951048363615008199669518490377282539217191200244625639389356095716256) (91422928425418782654417227956489854505984472005956670322088479604134838655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91422928425418782654417227956489854505984472005956670322088479604134838655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91422928425418782654417227956489854505984472005956670322088479604134838655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18285951048363615008199669518490377282539217191200244625639389356095716256 : Int) * 91422928425418782654417227956489854505984472005956670322088479604134838655 = (18285951048363615008199669518490377282539217191200244625639389356095716256 : Int) * 91422928425418782654417227956489854505984472005956670322088479604134838655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH3)) = q11EdgeS003G007082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 2 3 q11EdgeS003G007082P06LogH3 q11EdgeS003G007082P06LogH2 q11EdgeS003G007082P06LogH3_exact hBridge32
theorem q11EdgeS003G007082P06LogH1_exact : hsum (q11EdgeS003G007082P06LogY ^ 2) 1 5 = q11EdgeS003G007082P06LogH1 := by
  have hBridge1 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt2 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge6 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge8 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogH1 = N3.frac (108304503262646510014100831009352952117059357042233053013089311069980599432342164587559091046642167) (324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P06LogH2 = N3.frac (18285951048363615008199669518490377282539217191200244625639389356095716256) (91422928425418782654417227956489854505984472005956670322088479604134838655) := rfl
  have hInt19 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91422928425418782654417227956489854505984472005956670322088479604134838655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108297710307095775274949154505717870410294632992290980157181811091824192663034859416603928232440855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123828315569848936809 : Int) * (18285951048363615008199669518490377282539217191200244625639389356095716256 : Int) * (108297710307095775274949154505717870410294632992290980157181811091824192663034859416603928232440855 : Int) = (2264318516911579717225501211693902254908016647357618635833326052135589769101723651720938067104 : Int) * 1184579319130464552315241 * 91422928425418782654417227956489854505984472005956670322088479604134838655 := rfl
  have hBridge23 : ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH2) = N3.frac (2264318516911579717225501211693902254908016647357618635833326052135589769101723651720938067104) (108297710307095775274949154505717870410294632992290980157181811091824192663034859416603928232440855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108297710307095775274949154505717870410294632992290980157181811091824192663034859416603928232440855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108297710307095775274949154505717870410294632992290980157181811091824192663034859416603928232440855 + (2264318516911579717225501211693902254908016647357618635833326052135589769101723651720938067104 : Int) * 3) * (324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565 : Int) = (108304503262646510014100831009352952117059357042233053013089311069980599432342164587559091046642167 : Int) * 3 * 108297710307095775274949154505717870410294632992290980157181811091824192663034859416603928232440855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH2)) = N3.frac (108304503262646510014100831009352952117059357042233053013089311069980599432342164587559091046642167) (324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108304503262646510014100831009352952117059357042233053013089311069980599432342164587559091046642167 : Int) * 324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565 = (108304503262646510014100831009352952117059357042233053013089311069980599432342164587559091046642167 : Int) * 324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH2)) = q11EdgeS003G007082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 1 4 q11EdgeS003G007082P06LogH2 q11EdgeS003G007082P06LogH1 q11EdgeS003G007082P06LogH2_exact hBridge32
theorem q11EdgeS003G007082P06LogH0_exact : hsum (q11EdgeS003G007082P06LogY ^ 2) 0 6 = q11EdgeS003G007082P06LogH0 := by
  have hBridge1 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt2 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge6 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge8 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P06LogH0 = N3.frac (128291698327037020876894392680453526647391154856718619146163621372811835262404318245099401079643033207302581978959653512756) (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P06LogH1 = N3.frac (108304503262646510014100831009352952117059357042233053013089311069980599432342164587559091046642167) (324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565) := rfl
  have hInt19 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123828315569848936809 : Int) * (108304503262646510014100831009352952117059357042233053013089311069980599432342164587559091046642167 : Int) * (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 : Int) = (4470388069214241937174239186372551816578100345484954371326051501671207528062535175702267875386507989650024964805941701 : Int) * 1184579319130464552315241 * 324893130921287325824847463517153611230883898976872940471545433275472577989104578249811784697322565 := rfl
  have hBridge23 : ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH1) = N3.frac (4470388069214241937174239186372551816578100345484954371326051501671207528062535175702267875386507989650024964805941701) (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 + (4470388069214241937174239186372551816578100345484954371326051501671207528062535175702267875386507989650024964805941701 : Int) * 1) * (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 : Int) = (128291698327037020876894392680453526647391154856718619146163621372811835262404318245099401079643033207302581978959653512756 : Int) * 1 * 128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH1)) = N3.frac (128291698327037020876894392680453526647391154856718619146163621372811835262404318245099401079643033207302581978959653512756) (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128291698327037020876894392680453526647391154856718619146163621372811835262404318245099401079643033207302581978959653512756 : Int) * 128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 = (128291698327037020876894392680453526647391154856718619146163621372811835262404318245099401079643033207302581978959653512756 : Int) * 128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P06LogY ^ 2) * q11EdgeS003G007082P06LogH1)) = q11EdgeS003G007082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 0 5 q11EdgeS003G007082P06LogH1 q11EdgeS003G007082P06LogH0 q11EdgeS003G007082P06LogH1_exact hBridge32
theorem q11EdgeS003G007082P06LogP0_exact : (q11EdgeS003G007082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P06LogP0 := by
  have hBridge1 : q11EdgeS003G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P06LogP1_exact : (q11EdgeS003G007082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P06LogP1 := by
  have hBridge1 : q11EdgeS003G007082P06LogP1 = N3.frac (123828315569848936809) (1184579319130464552315241) := rfl
  have hBridge2 : q11EdgeS003G007082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt4 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge8 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge10 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123828315569848936809 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1 * 1184579319130464552315241 := rfl
  have hBridge15 : (q11EdgeS003G007082P06LogP0 * (q11EdgeS003G007082P06LogY ^ 2)) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123828315569848936809 : Int) * 1184579319130464552315241 = (123828315569848936809 : Int) * 1184579319130464552315241 := rfl
  have hBridge19 : (q11EdgeS003G007082P06LogP0 * (q11EdgeS003G007082P06LogY ^ 2)) = q11EdgeS003G007082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 0 q11EdgeS003G007082P06LogP0 q11EdgeS003G007082P06LogP1 q11EdgeS003G007082P06LogP0_exact hBridge19
theorem q11EdgeS003G007082P06LogP2_exact : (q11EdgeS003G007082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P06LogP2 := by
  have hBridge1 : q11EdgeS003G007082P06LogP2 = N3.frac (15333451736866092623927704452347675102481) (1403228163311594982087477113612574255773440888081) := rfl
  have hBridge2 : q11EdgeS003G007082P06LogP1 = N3.frac (123828315569848936809) (1184579319130464552315241) := rfl
  have hBridge3 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt4 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge8 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge10 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge9.trans hBridge8
  have hInt11 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1403228163311594982087477113612574255773440888081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123828315569848936809 : Int) * (123828315569848936809 : Int) * (1403228163311594982087477113612574255773440888081 : Int) = (15333451736866092623927704452347675102481 : Int) * 1184579319130464552315241 * 1184579319130464552315241 := rfl
  have hBridge15 : (q11EdgeS003G007082P06LogP1 * (q11EdgeS003G007082P06LogY ^ 2)) = N3.frac (15333451736866092623927704452347675102481) (1403228163311594982087477113612574255773440888081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1403228163311594982087477113612574255773440888081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1403228163311594982087477113612574255773440888081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15333451736866092623927704452347675102481 : Int) * 1403228163311594982087477113612574255773440888081 = (15333451736866092623927704452347675102481 : Int) * 1403228163311594982087477113612574255773440888081 := rfl
  have hBridge19 : (q11EdgeS003G007082P06LogP1 * (q11EdgeS003G007082P06LogY ^ 2)) = q11EdgeS003G007082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 1 q11EdgeS003G007082P06LogP1 q11EdgeS003G007082P06LogP2 q11EdgeS003G007082P06LogP1_exact hBridge19
theorem q11EdgeS003G007082P06LogP3_exact : (q11EdgeS003G007082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P06LogP3 := by
  have hBridge1 : q11EdgeS003G007082P06LogP3 = N3.frac (1898715500447702800120153635499529857957972810686757968123129) (1662235062280341502807585962845270081926990400108303096765245083711542521) := rfl
  have hBridge2 : q11EdgeS003G007082P06LogP2 = N3.frac (15333451736866092623927704452347675102481) (1403228163311594982087477113612574255773440888081) := rfl
  have hBridge3 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt4 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge8 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge10 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge9.trans hBridge8
  have hInt11 : (1403228163311594982087477113612574255773440888081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1662235062280341502807585962845270081926990400108303096765245083711542521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15333451736866092623927704452347675102481 : Int) * (123828315569848936809 : Int) * (1662235062280341502807585962845270081926990400108303096765245083711542521 : Int) = (1898715500447702800120153635499529857957972810686757968123129 : Int) * 1403228163311594982087477113612574255773440888081 * 1184579319130464552315241 := rfl
  have hBridge15 : (q11EdgeS003G007082P06LogP2 * (q11EdgeS003G007082P06LogY ^ 2)) = N3.frac (1898715500447702800120153635499529857957972810686757968123129) (1662235062280341502807585962845270081926990400108303096765245083711542521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1662235062280341502807585962845270081926990400108303096765245083711542521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1662235062280341502807585962845270081926990400108303096765245083711542521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1898715500447702800120153635499529857957972810686757968123129 : Int) * 1662235062280341502807585962845270081926990400108303096765245083711542521 = (1898715500447702800120153635499529857957972810686757968123129 : Int) * 1662235062280341502807585962845270081926990400108303096765245083711542521 := rfl
  have hBridge19 : (q11EdgeS003G007082P06LogP2 * (q11EdgeS003G007082P06LogY ^ 2)) = q11EdgeS003G007082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 2 q11EdgeS003G007082P06LogP2 q11EdgeS003G007082P06LogP3 q11EdgeS003G007082P06LogP2_exact hBridge19
theorem q11EdgeS003G007082P06LogP4_exact : (q11EdgeS003G007082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P06LogP4 := by
  have hBridge1 : q11EdgeS003G007082P06LogP4 = N3.frac (235114742166801792592552226379912752246268323139856825980289237867709173852355361) (1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561) := rfl
  have hBridge2 : q11EdgeS003G007082P06LogP3 = N3.frac (1898715500447702800120153635499529857957972810686757968123129) (1662235062280341502807585962845270081926990400108303096765245083711542521) := rfl
  have hBridge3 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt4 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge8 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge10 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge9.trans hBridge8
  have hInt11 : (1662235062280341502807585962845270081926990400108303096765245083711542521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1898715500447702800120153635499529857957972810686757968123129 : Int) * (123828315569848936809 : Int) * (1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561 : Int) = (235114742166801792592552226379912752246268323139856825980289237867709173852355361 : Int) * 1662235062280341502807585962845270081926990400108303096765245083711542521 * 1184579319130464552315241 := rfl
  have hBridge15 : (q11EdgeS003G007082P06LogP3 * (q11EdgeS003G007082P06LogY ^ 2)) = N3.frac (235114742166801792592552226379912752246268323139856825980289237867709173852355361) (1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235114742166801792592552226379912752246268323139856825980289237867709173852355361 : Int) * 1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561 = (235114742166801792592552226379912752246268323139856825980289237867709173852355361 : Int) * 1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561 := rfl
  have hBridge19 : (q11EdgeS003G007082P06LogP3 * (q11EdgeS003G007082P06LogY ^ 2)) = q11EdgeS003G007082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 3 q11EdgeS003G007082P06LogP3 q11EdgeS003G007082P06LogP4 q11EdgeS003G007082P06LogP3_exact hBridge19
theorem q11EdgeS003G007082P06LogP5_exact : (q11EdgeS003G007082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P06LogP5 := by
  have hBridge1 : q11EdgeS003G007082P06LogP5 = N3.frac (29113862488154400767589386186824363892067036274001010581370104435141771297398198046027160206301383049) (2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201) := rfl
  have hBridge2 : q11EdgeS003G007082P06LogP4 = N3.frac (235114742166801792592552226379912752246268323139856825980289237867709173852355361) (1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561) := rfl
  have hBridge3 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt4 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge8 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge10 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge9.trans hBridge8
  have hInt11 : (1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235114742166801792592552226379912752246268323139856825980289237867709173852355361 : Int) * (123828315569848936809 : Int) * (2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201 : Int) = (29113862488154400767589386186824363892067036274001010581370104435141771297398198046027160206301383049 : Int) * 1969049278310832277726348263740324916550811508950745093766942019851348957509724716665525967862561 * 1184579319130464552315241 := rfl
  have hBridge15 : (q11EdgeS003G007082P06LogP4 * (q11EdgeS003G007082P06LogY ^ 2)) = N3.frac (29113862488154400767589386186824363892067036274001010581370104435141771297398198046027160206301383049) (2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29113862488154400767589386186824363892067036274001010581370104435141771297398198046027160206301383049 : Int) * 2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201 = (29113862488154400767589386186824363892067036274001010581370104435141771297398198046027160206301383049 : Int) * 2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201 := rfl
  have hBridge19 : (q11EdgeS003G007082P06LogP4 * (q11EdgeS003G007082P06LogY ^ 2)) = q11EdgeS003G007082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 4 q11EdgeS003G007082P06LogP4 q11EdgeS003G007082P06LogP5 q11EdgeS003G007082P06LogP4_exact hBridge19
theorem q11EdgeS003G007082P06LogP6_exact : (q11EdgeS003G007082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P06LogP6 := by
  have hBridge1 : q11EdgeS003G007082P06LogP6 = N3.frac (3605120551640370492163512937444041406136277376765553298683343111962945320775016619083231397022351135025588667698904750641) (2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441) := rfl
  have hBridge2 : q11EdgeS003G007082P06LogP5 = N3.frac (29113862488154400767589386186824363892067036274001010581370104435141771297398198046027160206301383049) (2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201) := rfl
  have hBridge3 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hInt4 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge8 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge10 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge9.trans hBridge8
  have hInt11 : (2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29113862488154400767589386186824363892067036274001010581370104435141771297398198046027160206301383049 : Int) * (123828315569848936809 : Int) * (2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441 : Int) = (3605120551640370492163512937444041406136277376765553298683343111962945320775016619083231397022351135025588667698904750641 : Int) * 2332495053435778302453767608023039165374083213752238803487132642205639346452295558362249069304866303623871490072633592201 * 1184579319130464552315241 := rfl
  have hBridge15 : (q11EdgeS003G007082P06LogP5 * (q11EdgeS003G007082P06LogY ^ 2)) = N3.frac (3605120551640370492163512937444041406136277376765553298683343111962945320775016619083231397022351135025588667698904750641) (2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3605120551640370492163512937444041406136277376765553298683343111962945320775016619083231397022351135025588667698904750641 : Int) * 2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441 = (3605120551640370492163512937444041406136277376765553298683343111962945320775016619083231397022351135025588667698904750641 : Int) * 2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441 := rfl
  have hBridge19 : (q11EdgeS003G007082P06LogP5 * (q11EdgeS003G007082P06LogY ^ 2)) = q11EdgeS003G007082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06LogY ^ 2) 5 q11EdgeS003G007082P06LogP5 q11EdgeS003G007082P06LogP6 q11EdgeS003G007082P06LogP5_exact hBridge19
def q11EdgeS003G007082P06LogPositive : QI := ⟨((739639421617 : Rat) / 1099511627776), ((739639421619 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P06LogPositive_exact : logPos q11EdgeS003G007082P06LogArgument q11EdgeS003G007082P06LogK = q11EdgeS003G007082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P06LogArgument q11EdgeS003G007082P06LogK q11EdgeS003G007082P06LogDown q11EdgeS003G007082P06LogUp q11EdgeS003G007082P06LogY q11EdgeS003G007082P06LogH0 q11EdgeS003G007082P06LogP6 q11EdgeS003G007082P06LogPositive
    q11EdgeS003G007082P06LogDown_exact q11EdgeS003G007082P06LogUp_exact q11EdgeS003G007082P06LogY_exact q11EdgeS003G007082P06LogH0_exact q11EdgeS003G007082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P06LogDown = N3.frac (538627996691) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G007082P06LogUp = N3.frac (1077255993383) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082P06LogY = N3.frac (-11127817197) (1088383810579) := rfl
  have hBridge7 : q11EdgeS003G007082P06LogH0 = N3.frac (128291698327037020876894392680453526647391154856718619146163621372811835262404318245099401079643033207302581978959653512756) (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055) := rfl
  have hBridge8 : q11EdgeS003G007082P06LogP6 = N3.frac (3605120551640370492163512937444041406136277376765553298683343111962945320775016619083231397022351135025588667698904750641) (2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (538627996691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538627996690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1088383810579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1088383810578 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11127817197 : Int) * 1 < (0 : Int) * 1088383810579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11127817196 rfl
  have hBridge16 : q11EdgeS003G007082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082P06LogY) = N3.frac (11127817197) (1088383810579) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11127817197) (1088383810579))
  have hInt18 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11127817197 : Int) * (128291698327037020876894392680453526647391154856718619146163621372811835262404318245099401079643033207302581978959653512756 : Int) * (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 : Int) = (-1427606566875938690969553442822421679586137048200283521124773002488172288678113780134877976308452111545463737727969524528407675664932 : Int) * 1088383810579 * 128287227938967806634957218441267154095574576756373134191792295321310164054876255709923698811767646699312931953994847571055 := rfl
  have hBridge22 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0) = N3.frac (-1427606566875938690969553442822421679586137048200283521124773002488172288678113780134877976308452111545463737727969524528407675664932) (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1427606566875938690969553442822421679586137048200283521124773002488172288678113780134877976308452111545463737727969524528407675664932 : Int) * (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 : Int) = (-2855213133751877381939106885644843359172274096400567042249546004976344577356227560269755952616904223090927475455939049056815351329864 : Int) * 1 * 139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) = N3.frac (-2855213133751877381939106885644843359172274096400567042249546004976344577356227560269755952616904223090927475455939049056815351329864) (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007232116053692846668511972732529152016020981617603367238233752099162463966205920093334276908146060770789629245076906049857096582343698102407612086219730339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11127817197 : Int) * (3605120551640370492163512937444041406136277376765553298683343111962945320775016619083231397022351135025588667698904750641 : Int) * (3007232116053692846668511972732529152016020981617603367238233752099162463966205920093334276908146060770789629245076906049857096582343698102407612086219730339 : Int) = (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277 : Int) * 1088383810579 * 2763025402274130794679673012237290150365825438505733044984759851447061225560087548981497240433831111985763014432675290064575752587641245191035441 := rfl
  have hBridge32 : ((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) = N3.frac (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277) (3007232116053692846668511972732529152016020981617603367238233752099162463966205920093334276908146060770789629245076906049857096582343698102407612086219730339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1088383810579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11127817197 : Int) * (-11127817197 : Int) * (1184579319130464552315241 : Int) = (123828315569848936809 : Int) * 1088383810579 * 1088383810579 := rfl
  have hBridge37 : (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) = N3.frac (123828315569848936809) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082P06LogY ^ 2) = (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogY) := pow_two q11EdgeS003G007082P06LogY
  have hBridge39 : (q11EdgeS003G007082P06LogY ^ 2) = N3.frac (123828315569848936809) (1184579319130464552315241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1184579319130464552315241 - (123828315569848936809 : Int) * 1) * (1184579319130464552315241 : Int) = (1184455490814894703378432 : Int) * 1 * 1184579319130464552315241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2)) = N3.frac (1184455490814894703378432) (1184579319130464552315241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3007232116053692846668511972732529152016020981617603367238233752099162463966205920093334276908146060770789629245076906049857096582343698102407612086219730339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1184579319130464552315241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3006917759318398982528322474231261096285755311119969181379469217016455364839721461639527157386552098539889616765605013770408634405030578130402589609692233728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1184455490814894703378432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277 : Int) * 1184579319130464552315241 * (3006917759318398982528322474231261096285755311119969181379469217016455364839721461639527157386552098539889616765605013770408634405030578130402589609692233728 : Int) = (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277 : Int) * 3007232116053692846668511972732529152016020981617603367238233752099162463966205920093334276908146060770789629245076906049857096582343698102407612086219730339 * (1184455490814894703378432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))) = N3.frac (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277) (3006917759318398982528322474231261096285755311119969181379469217016455364839721461639527157386552098539889616765605013770408634405030578130402589609692233728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3006917759318398982528322474231261096285755311119969181379469217016455364839721461639527157386552098539889616765605013770408634405030578130402589609692233728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277 : Int) * (1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864 : Int) = (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277 : Int) * 1 * 3006917759318398982528322474231261096285755311119969181379469217016455364839721461639527157386552098539889616765605013770408634405030578130402589609692233728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2)))) = N3.frac (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277) (1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G007082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G007082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1077255993383 : Int) * 549755813888 - (538627996691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G007082P06LogUp - q11EdgeS003G007082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077255993382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (538627996691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1077255993382 : Int) = (1 : Int) * 1099511627776 * (538627996691 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082P06LogUp - q11EdgeS003G007082P06LogDown) / q11EdgeS003G007082P06LogDown) = N3.frac (1) (1077255993382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2855213133751877381939106885644843359172274096400567042249546004976344577356227560269755952616904223090927475455939049056815351329864 : Int) * 1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864 - (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277 : Int) * 139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845) * (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) = (-1690936436859606761277772910380992668114488517601616497210781238771274673019437111770256597932655880411357769640676599270784140140770689657398086807839076859 : Int) * 139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 * 1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) = N3.frac (-1690936436859606761277772910380992668114488517601616497210781238771274673019437111770256597932655880411357769640676599270784140140770689657398086807839076859) (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1690936436859606761277772910380992668114488517601616497210781238771274673019437111770256597932655880411357769640676599270784140140770689657398086807839076859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520) * (7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 : Int) = (5304867664045118924939673554099443375974499126260932978858350697447356371789110684138584152271779968258330975067255110410206349461514227897040207756613719951880935498865909 : Int) * 82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) + ((q11EdgeS003G007082P06LogK : Rat) * L2.lo)) = N3.frac (5304867664045118924939673554099443375974499126260932978858350697447356371789110684138584152271779968258330975067255110410206349461514227897040207756613719951880935498865909) (7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2855213133751877381939106885644843359172274096400567042249546004976344577356227560269755952616904223090927475455939049056815351329864 : Int) * 1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864 + (40117122471801841322148493001221789184383328718733772234308582938752759367290911301795180714115653553710214611468190702247916573277 : Int) * 139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845) * (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) = (-1690936436859606761277768497497520769911943081267386362813970956605115612304491337826133335129125478411114572170798046548893232017163428156420839537016016389 : Int) * 139625741992830533829360376635748835879892244210576513515244213807500469536809853255874362178089965761345600701261844521117103363190845 * 1503458879659199491264161237115630548142877655559984590689734608508227682419860730819763578693276049269944808382802506885204317202515289065201294804846116864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) = N3.frac (-1690936436859606761277768497497520769911943081267386362813970956605115612304491337826133335129125478411114572170798046548893232017163428156420839537016016389) (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1077255993382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1690936436859606761277768497497520769911943081267386362813970956605115612304491337826133335129125478411114572170798046548893232017163428156420839537016016389 : Int) * 1077255993382 + (1 : Int) * 82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520) * (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) = (-1690936436782846697848784048311303238744098760681887665484246609359845097647666229836982283877344421714825838642383442265322763133856581394032834483370561029 : Int) * 82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 * 1077255993382 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) + ((q11EdgeS003G007082P06LogUp - q11EdgeS003G007082P06LogDown) / q11EdgeS003G007082P06LogDown)) = N3.frac (-1690936436782846697848784048311303238744098760681887665484246609359845097647666229836982283877344421714825838642383442265322763133856581394032834483370561029) (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1690936436782846697848784048311303238744098760681887665484246609359845097647666229836982283877344421714825838642383442265322763133856581394032834483370561029 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520) * (7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 : Int) = (5304867664052439335049353644093010404152706392587941084315121870969087627116307404776976299010633785138711503309978893876098029365304534574100477090511010823366270964704011 : Int) * 82690238381255972019528868041359680147858271055799152487935403467952522533092340195086996828130182709846964461054137878686237446138340898586071214266536427520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) + ((q11EdgeS003G007082P06LogUp - q11EdgeS003G007082P06LogDown) / q11EdgeS003G007082P06LogDown)) + ((q11EdgeS003G007082P06LogK : Rat) * L2.hi)) = N3.frac (5304867664052439335049353644093010404152706392587941084315121870969087627116307404776976299010633785138711503309978893876098029365304534574100477090511010823366270964704011) (7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (739639421617 : Int) * 7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 ≤ (5304867664045118924939673554099443375974499126260932978858350697447356371789110684138584152271779968258330975067255110410206349461514227897040207756613719951880935498865909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2580630255822326399582438889671087063509832692266860074923654481168718108524499674763055782266769145533309746656726929215861522060121969484193008990031783299718206543888384 rfl
  have hInt115 : (5304867664045118924939673554099443375974499126260932978858350697447356371789110684138584152271779968258330975067255110410206349461514227897040207756613719951880935498865909 : Int) * 1099511627776 < ((739639421617 : Int)+1) * 7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5305325400349088168320018160782068468169155865148067644949335504102022642083214043182710364214762256086311955638017360057041676767463336548566773254320216700281793456111615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) + ((q11EdgeS003G007082P06LogK : Rat) * L2.lo))) = N3.frac (739639421617) 1099511627776 := root129_rdn_cert (739639421617 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((739639421619 : Int)-1) * 7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 < (5304867664052439335049353644093010404152706392587941084315121870969087627116307404776976299010633785138711503309978893876098029365304534574100477090511010823366270964704011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2743550635333154275125034360001462740550678877572273355083147550319915150004469097069499818443058630365656030893898586254585489897314957221818766849066604256792976646209535 rfl
  have hInt119 : (5304867664052439335049353644093010404152706392587941084315121870969087627116307404776976299010633785138711503309978893876098029365304534574100477090511010823366270964704011 : Int) * 1099511627776 ≤ (739639421619 : Int) * 7885955656171414567902457050453155531678988557414927719872989985270740750607713717945766146481531401619621702294744289272903198827585306032759782244352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5142405020838260292777422690451692791128309679842654364789842434950825600603244620876266328038472771253965671400845703018317708930270348810941015395285395743207023353790464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) + ((q11EdgeS003G007082P06LogUp - q11EdgeS003G007082P06LogDown) / q11EdgeS003G007082P06LogDown)) + ((q11EdgeS003G007082P06LogK : Rat) * L2.hi))) = N3.frac (739639421619) 1099511627776 := root129_rup_cert (739639421619 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082P06LogPositive.lo = N3.frac (739639421617) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G007082P06LogPositive.hi = N3.frac (739639421619) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (739639421617 : Int) * 1099511627776 = (739639421617 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) + ((q11EdgeS003G007082P06LogK : Rat) * L2.lo))) = q11EdgeS003G007082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (739639421619 : Int) * 1099511627776 = (739639421619 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082P06LogY * q11EdgeS003G007082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P06LogY) * q11EdgeS003G007082P06LogP6) / ((1 : Rat) - (q11EdgeS003G007082P06LogY ^ 2))))) + ((q11EdgeS003G007082P06LogUp - q11EdgeS003G007082P06LogDown) / q11EdgeS003G007082P06LogDown)) + ((q11EdgeS003G007082P06LogK : Rat) * L2.hi))) = q11EdgeS003G007082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082P06LogValue : QI := ⟨((739639421617 : Rat) / 1099511627776), ((739639421619 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P06LogValue_exact : logI q11EdgeS003G007082P06LogArgument = q11EdgeS003G007082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P06LogArgument q11EdgeS003G007082P06LogK q11EdgeS003G007082P06LogPositive q11EdgeS003G007082P06LogValue q11EdgeS003G007082P06LogK_exact q11EdgeS003G007082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P06LogArgument = N3.frac (49935430940377089160816977704492906049207681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (49935430940377089160816977704492906049207681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49935430940377089160816977704492906049207680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P06LogPositive.lo = N3.frac (739639421617) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G007082P06LogPositive.hi = N3.frac (739639421619) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G007082P06LogValue.lo = N3.frac (739639421617) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G007082P06LogValue.hi = N3.frac (739639421619) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (739639421617 : Int) * 1099511627776 = (739639421617 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G007082P06LogPositive.lo = q11EdgeS003G007082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (739639421619 : Int) * 1099511627776 = (739639421619 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G007082P06LogPositive.hi = q11EdgeS003G007082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P06AtanMagnitude : Rat := ((2325549958783109594347 : Rat) / 374431041450000000000)
def q11EdgeS003G007082P06AtanReduced : Rat := ((374431041450000000000 : Rat) / 2325549958783109594347)
def q11EdgeS003G007082P06AtanRatio : Rat := ((-827825792983109594347 : Rat) / 9676630876582438377388)
def q11EdgeS003G007082P06AtanDown : Rat := ((-11757760743 : Rat) / 137438953472)
def q11EdgeS003G007082P06AtanUp : Rat := ((-94062085943 : Rat) / 1099511627776)
def q11EdgeS003G007082P06AtanIndex : Nat := 1
theorem q11EdgeS003G007082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P06AtanArgument = q11EdgeS003G007082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P06AtanArgument = N3.frac (2325549958783109594347) (374431041450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt5 : (0 : Int) * 374431041450000000000 ≤ (2325549958783109594347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2325549958783109594347 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P06AtanMagnitude = N3.frac (2325549958783109594347) (374431041450000000000) := rfl
  have hInt8 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2325549958783109594347 : Int) * 374431041450000000000 = (2325549958783109594347 : Int) * 374431041450000000000 := rfl
  have hBridge11 : q11EdgeS003G007082P06AtanArgument = q11EdgeS003G007082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P06AtanMagnitude = q11EdgeS003G007082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P06AtanMagnitude = N3.frac (2325549958783109594347) (374431041450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt5 : (1 : Int) * 374431041450000000000 < (2325549958783109594347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951118917333109594346 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (374431041450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 374431041450000000000 * (2325549958783109594347 : Int) = (374431041450000000000 : Int) * 1 * (2325549958783109594347 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P06AtanMagnitude) = N3.frac (374431041450000000000) (2325549958783109594347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P06AtanReduced = N3.frac (374431041450000000000) (2325549958783109594347) := rfl
  have hInt14 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (374431041450000000000 : Int) * 2325549958783109594347 = (374431041450000000000 : Int) * 2325549958783109594347 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P06AtanMagnitude) = q11EdgeS003G007082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P06AtanIndex_exact : atIdx q11EdgeS003G007082P06AtanReduced = q11EdgeS003G007082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P06AtanReduced = N3.frac (374431041450000000000) (2325549958783109594347) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2325549958783109594347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2325549958783109594346 rfl
  have hInt12 : (1 : Int) * 2325549958783109594347 ≤ (374431041450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669898372816890405653 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G007082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2325549958783109594347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2325549958783109594346 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (374431041450000000000 : Int) * 8 < (3 : Int) * 2325549958783109594347 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3981201544749328783040 rfl
  have hBridge25 : q11EdgeS003G007082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G007082P06AtanIndex]
theorem q11EdgeS003G007082P06AtanRatio_exact : (q11EdgeS003G007082P06AtanReduced - (q11EdgeS003G007082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P06AtanReduced * ((q11EdgeS003G007082P06AtanIndex : Rat) / 4)) = q11EdgeS003G007082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P06AtanReduced = N3.frac (374431041450000000000) (2325549958783109594347) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G007082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G007082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9302199835132438377388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((374431041450000000000 : Int) * 4 - (1 : Int) * 2325549958783109594347) * (9302199835132438377388 : Int) = (-827825792983109594347 : Int) * 2325549958783109594347 * 4 := rfl
  have hBridge16 : (q11EdgeS003G007082P06AtanReduced - ((q11EdgeS003G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-827825792983109594347) (9302199835132438377388) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (374431041450000000000 : Int) * (1 : Int) * (2325549958783109594347 : Int) = (93607760362500000000 : Int) * 2325549958783109594347 * 4 := rfl
  have hBridge22 : (q11EdgeS003G007082P06AtanReduced * ((q11EdgeS003G007082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (93607760362500000000) (2325549958783109594347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2325549958783109594347 + (93607760362500000000 : Int) * 1) * (2325549958783109594347 : Int) = (2419157719145609594347 : Int) * 1 * 2325549958783109594347 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P06AtanReduced * ((q11EdgeS003G007082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2419157719145609594347) (2325549958783109594347) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9302199835132438377388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2325549958783109594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9676630876582438377388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2419157719145609594347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-827825792983109594347 : Int) * 2325549958783109594347 * (9676630876582438377388 : Int) = (-827825792983109594347 : Int) * 9302199835132438377388 * (2419157719145609594347 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P06AtanReduced - ((q11EdgeS003G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P06AtanReduced * ((q11EdgeS003G007082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-827825792983109594347) (9676630876582438377388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P06AtanRatio = N3.frac (-827825792983109594347) (9676630876582438377388) := rfl
  have hInt35 : (9676630876582438377388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9676630876582438377388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-827825792983109594347 : Int) * 9676630876582438377388 = (-827825792983109594347 : Int) * 9676630876582438377388 := rfl
  have hBridge38 : ((q11EdgeS003G007082P06AtanReduced - ((q11EdgeS003G007082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P06AtanReduced * ((q11EdgeS003G007082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P06AtanDown_exact : rdn q11EdgeS003G007082P06AtanRatio = q11EdgeS003G007082P06AtanDown := by
  have hBridge1 : q11EdgeS003G007082P06AtanRatio = N3.frac (-827825792983109594347) (9676630876582438377388) := rfl
  have hInt2 : 0 < (9676630876582438377388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-94062085944 : Int) * 9676630876582438377388 ≤ (-827825792983109594347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3644546700280944452000 rfl
  have hInt4 : (-827825792983109594347 : Int) * 1099511627776 < ((-94062085944 : Int)+1) * 9676630876582438377388 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6032084176301493925387 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P06AtanRatio) = N3.frac (-94062085944) 1099511627776 := root129_rdn_cert (-94062085944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94062085944 : Int) * 137438953472 = (-11757760743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P06AtanRatio) = q11EdgeS003G007082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P06AtanUp_exact : rup q11EdgeS003G007082P06AtanRatio = q11EdgeS003G007082P06AtanUp := by
  have hBridge1 : q11EdgeS003G007082P06AtanRatio = N3.frac (-827825792983109594347) (9676630876582438377388) := rfl
  have hInt2 : 0 < (9676630876582438377388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-94062085943 : Int)-1) * 9676630876582438377388 < (-827825792983109594347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3644546700280944451999 rfl
  have hInt4 : (-827825792983109594347 : Int) * 1099511627776 ≤ (-94062085943 : Int) * 9676630876582438377388 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6032084176301493925388 rfl
  have hBridge5 : (rup q11EdgeS003G007082P06AtanRatio) = N3.frac (-94062085943) 1099511627776 := root129_rup_cert (-94062085943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P06AtanUp = N3.frac (-94062085943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94062085943 : Int) * 1099511627776 = (-94062085943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P06AtanRatio) = q11EdgeS003G007082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P06AtanH0 : Rat := ((923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G007082P06AtanH1 : Rat := ((48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G007082P06AtanH2 : Rat := ((516281314721919318115201895773321992648930114924309616290576598071533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G007082P06AtanH3 : Rat := ((3902723189455083849369093212557597745627233575 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G007082P06AtanH4 : Rat := ((206539920807057702194183 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G007082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P06AtanP1 : Rat := ((138244937689631912049 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G007082P06AtanP2 : Rat := ((19111662796810209944399265942359671378401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G007082P06AtanP3 : Rat := ((2642090632490283831720214085168938151549295401290981030253649 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G007082P06AtanP4 : Rat := ((365255654858979456119305799114613885476504945781825710466632790937924875329316801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G007082P06AtanP5 : Rat := ((50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G007082P06AtanP6 : Rat := ((6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G007082P06AtanH6_exact : hsum (-q11EdgeS003G007082P06AtanDown ^ 2) 6 0 = q11EdgeS003G007082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge8 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (-138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P06AtanH5_exact : hsum (-q11EdgeS003G007082P06AtanDown ^ 2) 5 1 = q11EdgeS003G007082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge8 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (-138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-138244937689631912049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH6)) = q11EdgeS003G007082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P06AtanDown ^ 2) 5 0 q11EdgeS003G007082P06AtanH6 q11EdgeS003G007082P06AtanH5 q11EdgeS003G007082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_26a28ac4f99ffb20 : q11EdgeS003G007082P06AtanH4 = N3.frac (206539920807057702194183) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanH4_exact : hsum (-q11EdgeS003G007082P06AtanDown ^ 2) 4 2 = q11EdgeS003G007082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge8 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (-138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P06AtanH4 = N3.frac (206539920807057702194183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_26a28ac4f99ffb20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-138244937689631912049 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-138244937689631912049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH5) = N3.frac (-138244937689631912049) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-138244937689631912049 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206539920807057702194183 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH5)) = N3.frac (206539920807057702194183) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206539920807057702194183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206539920807057702194183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH5)) = q11EdgeS003G007082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P06AtanDown ^ 2) 4 1 q11EdgeS003G007082P06AtanH5 q11EdgeS003G007082P06AtanH4 q11EdgeS003G007082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_852507b5c6c61bc4 : q11EdgeS003G007082P06AtanH3 = N3.frac (3902723189455083849369093212557597745627233575) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanH3_exact : hsum (-q11EdgeS003G007082P06AtanDown ^ 2) 3 3 = q11EdgeS003G007082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge8 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (-138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P06AtanH3 = N3.frac (3902723189455083849369093212557597745627233575) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_852507b5c6c61bc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P06AtanH4 = N3.frac (206539920807057702194183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_26a28ac4f99ffb20
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-138244937689631912049 : Int) * (206539920807057702194183 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-3172566498043689077313314775501982775045663 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH4) = N3.frac (-3172566498043689077313314775501982775045663) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-3172566498043689077313314775501982775045663 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3902723189455083849369093212557597745627233575 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH4)) = N3.frac (3902723189455083849369093212557597745627233575) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3902723189455083849369093212557597745627233575 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3902723189455083849369093212557597745627233575 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH4)) = q11EdgeS003G007082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P06AtanDown ^ 2) 3 2 q11EdgeS003G007082P06AtanH4 q11EdgeS003G007082P06AtanH3 q11EdgeS003G007082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_553a2e51887d8e58 : q11EdgeS003G007082P06AtanH2 = N3.frac (516281314721919318115201895773321992648930114924309616290576598071533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanH2_exact : hsum (-q11EdgeS003G007082P06AtanDown ^ 2) 2 4 = q11EdgeS003G007082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge8 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (-138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P06AtanH2 = N3.frac (516281314721919318115201895773321992648930114924309616290576598071533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_553a2e51887d8e58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P06AtanH3 = N3.frac (3902723189455083849369093212557597745627233575) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_852507b5c6c61bc4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-138244937689631912049 : Int) * (3902723189455083849369093212557597745627233575 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-539531724146099586427628930361179563716983041919280794133579845175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH3) = N3.frac (-539531724146099586427628930361179563716983041919280794133579845175) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-539531724146099586427628930361179563716983041919280794133579845175 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (516281314721919318115201895773321992648930114924309616290576598071533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH3)) = N3.frac (516281314721919318115201895773321992648930114924309616290576598071533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (516281314721919318115201895773321992648930114924309616290576598071533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (516281314721919318115201895773321992648930114924309616290576598071533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH3)) = q11EdgeS003G007082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P06AtanDown ^ 2) 2 3 q11EdgeS003G007082P06AtanH3 q11EdgeS003G007082P06AtanH2 q11EdgeS003G007082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5a48f365ff6f044 : q11EdgeS003G007082P06AtanH1 = N3.frac (48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanH1_exact : hsum (-q11EdgeS003G007082P06AtanDown ^ 2) 1 5 = q11EdgeS003G007082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge8 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (-138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P06AtanH1 = N3.frac (48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d5a48f365ff6f044
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P06AtanH2 = N3.frac (516281314721919318115201895773321992648930114924309616290576598071533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_553a2e51887d8e58
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-138244937689631912049 : Int) * (516281314721919318115201895773321992648930114924309616290576598071533 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-71373278184052978878767796906360431390291464130138340222013887087821259187186068866601117 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH2) = N3.frac (-71373278184052978878767796906360431390291464130138340222013887087821259187186068866601117) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-71373278184052978878767796906360431390291464130138340222013887087821259187186068866601117 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH2)) = N3.frac (48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH2)) = q11EdgeS003G007082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P06AtanDown ^ 2) 1 4 q11EdgeS003G007082P06AtanH2 q11EdgeS003G007082P06AtanH1 q11EdgeS003G007082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e7ae0e469164b25 : q11EdgeS003G007082P06AtanH0 = N3.frac (923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanH0_exact : hsum (-q11EdgeS003G007082P06AtanDown ^ 2) 0 6 = q11EdgeS003G007082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge8 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (-138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P06AtanH0 = N3.frac (923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9e7ae0e469164b25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P06AtanH1 = N3.frac (48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d5a48f365ff6f044
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-138244937689631912049 : Int) * (48802058345996412514198170986631580706130083830196176010266087901326336247993731285938196009 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2248879171722685019775900706607715578179580924401978779106330993294422674566498889281089480015108697842803604147 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH1) = N3.frac (-2248879171722685019775900706607715578179580924401978779106330993294422674566498889281089480015108697842803604147) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2248879171722685019775900706607715578179580924401978779106330993294422674566498889281089480015108697842803604147 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH1)) = N3.frac (923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P06AtanDown ^ 2)) * q11EdgeS003G007082P06AtanH1)) = q11EdgeS003G007082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P06AtanDown ^ 2) 0 5 q11EdgeS003G007082P06AtanH1 q11EdgeS003G007082P06AtanH0 q11EdgeS003G007082P06AtanH1_exact hBridge33
theorem q11EdgeS003G007082P06AtanP0_exact : (q11EdgeS003G007082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f672e726e35fb588 : q11EdgeS003G007082P06AtanP1 = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanP1_exact : (q11EdgeS003G007082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P06AtanP1 = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f672e726e35fb588
  have hBridge2 : q11EdgeS003G007082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge10 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (138244937689631912049 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P06AtanP0 * (q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138244937689631912049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (138244937689631912049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P06AtanP0 * (q11EdgeS003G007082P06AtanDown ^ 2)) = q11EdgeS003G007082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06AtanDown ^ 2) 0 q11EdgeS003G007082P06AtanP0 q11EdgeS003G007082P06AtanP1 q11EdgeS003G007082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c86d50df1e29a9ee : q11EdgeS003G007082P06AtanP2 = N3.frac (19111662796810209944399265942359671378401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanP2_exact : (q11EdgeS003G007082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P06AtanP2 = N3.frac (19111662796810209944399265942359671378401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c86d50df1e29a9ee
  have hBridge2 : q11EdgeS003G007082P06AtanP1 = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f672e726e35fb588
  have hBridge3 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge10 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138244937689631912049 : Int) * (138244937689631912049 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (19111662796810209944399265942359671378401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P06AtanP1 * (q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (19111662796810209944399265942359671378401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19111662796810209944399265942359671378401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (19111662796810209944399265942359671378401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P06AtanP1 * (q11EdgeS003G007082P06AtanDown ^ 2)) = q11EdgeS003G007082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06AtanDown ^ 2) 1 q11EdgeS003G007082P06AtanP1 q11EdgeS003G007082P06AtanP2 q11EdgeS003G007082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_baff70bc7889b3fd : q11EdgeS003G007082P06AtanP3 = N3.frac (2642090632490283831720214085168938151549295401290981030253649) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanP3_exact : (q11EdgeS003G007082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P06AtanP3 = N3.frac (2642090632490283831720214085168938151549295401290981030253649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_baff70bc7889b3fd
  have hBridge2 : q11EdgeS003G007082P06AtanP2 = N3.frac (19111662796810209944399265942359671378401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c86d50df1e29a9ee
  have hBridge3 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge10 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19111662796810209944399265942359671378401 : Int) * (138244937689631912049 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2642090632490283831720214085168938151549295401290981030253649 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P06AtanP2 * (q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (2642090632490283831720214085168938151549295401290981030253649) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2642090632490283831720214085168938151549295401290981030253649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2642090632490283831720214085168938151549295401290981030253649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P06AtanP2 * (q11EdgeS003G007082P06AtanDown ^ 2)) = q11EdgeS003G007082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06AtanDown ^ 2) 2 q11EdgeS003G007082P06AtanP2 q11EdgeS003G007082P06AtanP3 q11EdgeS003G007082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ddf20d1ff64b423 : q11EdgeS003G007082P06AtanP4 = N3.frac (365255654858979456119305799114613885476504945781825710466632790937924875329316801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanP4_exact : (q11EdgeS003G007082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P06AtanP4 = N3.frac (365255654858979456119305799114613885476504945781825710466632790937924875329316801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0ddf20d1ff64b423
  have hBridge2 : q11EdgeS003G007082P06AtanP3 = N3.frac (2642090632490283831720214085168938151549295401290981030253649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_baff70bc7889b3fd
  have hBridge3 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge10 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2642090632490283831720214085168938151549295401290981030253649 : Int) * (138244937689631912049 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (365255654858979456119305799114613885476504945781825710466632790937924875329316801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P06AtanP3 * (q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (365255654858979456119305799114613885476504945781825710466632790937924875329316801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (365255654858979456119305799114613885476504945781825710466632790937924875329316801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (365255654858979456119305799114613885476504945781825710466632790937924875329316801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P06AtanP3 * (q11EdgeS003G007082P06AtanDown ^ 2)) = q11EdgeS003G007082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06AtanDown ^ 2) 3 q11EdgeS003G007082P06AtanP3 q11EdgeS003G007082P06AtanP4 q11EdgeS003G007082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cef11e4e234dc5da : q11EdgeS003G007082P06AtanP5 = N3.frac (50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanP5_exact : (q11EdgeS003G007082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P06AtanP5 = N3.frac (50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cef11e4e234dc5da
  have hBridge2 : q11EdgeS003G007082P06AtanP4 = N3.frac (365255654858979456119305799114613885476504945781825710466632790937924875329316801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0ddf20d1ff64b423
  have hBridge3 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge10 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (365255654858979456119305799114613885476504945781825710466632790937924875329316801 : Int) * (138244937689631912049 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P06AtanP4 * (q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P06AtanP4 * (q11EdgeS003G007082P06AtanDown ^ 2)) = q11EdgeS003G007082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06AtanDown ^ 2) 4 q11EdgeS003G007082P06AtanP4 q11EdgeS003G007082P06AtanP5 q11EdgeS003G007082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_129af8cb8735c83f : q11EdgeS003G007082P06AtanP6 = N3.frac (6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanP6_exact : (q11EdgeS003G007082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P06AtanP6 = N3.frac (6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_129af8cb8735c83f
  have hBridge2 : q11EdgeS003G007082P06AtanP5 = N3.frac (50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cef11e4e234dc5da
  have hBridge3 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11757760743 : Int) * (-11757760743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (138244937689631912049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P06AtanDown ^ 2) = (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanDown) := pow_two q11EdgeS003G007082P06AtanDown
  have hBridge10 : (q11EdgeS003G007082P06AtanDown ^ 2) = N3.frac (138244937689631912049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50494745246765314442615314462701404082969706349324128313765432688519438929916667248963231018490035249 : Int) * (138244937689631912049 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P06AtanP5 * (q11EdgeS003G007082P06AtanDown ^ 2)) = N3.frac (6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P06AtanP5 * (q11EdgeS003G007082P06AtanDown ^ 2)) = q11EdgeS003G007082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P06AtanDown ^ 2) 5 q11EdgeS003G007082P06AtanP5 q11EdgeS003G007082P06AtanP6 q11EdgeS003G007082P06AtanP5_exact hBridge19
def q11EdgeS003G007082P06AtanSeries : QI := ⟨((-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063 : Rat) / (5005 * 2 ^ 481)), ((-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G007082P06AtanShifted : QI := ⟨((475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497 : Rat) / (477313995361328125 * 2 ^ 481)), ((475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G007082P06AtanPositive : QI := ⟨((4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281 : Rat) / (477313995361328125 * 2 ^ 481)), ((4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G007082P06AtanValue : QI := ⟨((1551585557443 : Rat) / 1099511627776), ((1551585557445 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dd307cbeb37febb8 : q11EdgeS003G007082P06AtanSeries.lo = N3.frac (-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_091568b317f994a9 : q11EdgeS003G007082P06AtanSeries.hi = N3.frac (-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanSeries_exact : atser q11EdgeS003G007082P06AtanRatio = q11EdgeS003G007082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P06AtanRatio q11EdgeS003G007082P06AtanDown q11EdgeS003G007082P06AtanUp q11EdgeS003G007082P06AtanH0 q11EdgeS003G007082P06AtanP6 q11EdgeS003G007082P06AtanSeries
    q11EdgeS003G007082P06AtanDown_exact q11EdgeS003G007082P06AtanUp_exact q11EdgeS003G007082P06AtanH0_exact q11EdgeS003G007082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P06AtanDown = N3.frac (-11757760743) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G007082P06AtanUp = N3.frac (-94062085943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082P06AtanH0 = N3.frac (923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9e7ae0e469164b25
  have hBridge7 : q11EdgeS003G007082P06AtanP6 = N3.frac (6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_129af8cb8735c83f
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11757760743 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11757760742 rfl
  have hBridge11 : q11EdgeS003G007082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-11757760743 : Int) * (923640548661033326743372929771620514094409507157214047048536061623563663386616733861847603643196104785467241334093 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-10859944583689678862997922269077655636112726299019068851635432320977365685128428664987710539564594939897081167070505622911099 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanH0) = N3.frac (-10859944583689678862997922269077655636112726299019068851635432320977365685128428664987710539564594939897081167070505622911099) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G007082P06AtanDown) = N3.frac (11757760743) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11757760743) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11757760743 : Int) * (6980642910292908061858462394564858458343862218666188139144872602674384010007144399226002930603810478303972994621277815201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (82076729171543225041027644765156469348866963989634188723889804677461109124568921566751816842256436128014506897090210448067126454343 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G007082P06AtanDown) * q11EdgeS003G007082P06AtanP6) = N3.frac (82076729171543225041027644765156469348866963989634188723889804677461109124568921566751816842256436128014506897090210448067126454343) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (82076729171543225041027644765156469348866963989634188723889804677461109124568921566751816842256436128014506897090210448067126454343 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (82076729171543225041027644765156469348866963989634188723889804677461109124568921566751816842256436128014506897090210448067126454343 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G007082P06AtanDown) * q11EdgeS003G007082P06AtanP6) / (13 : Rat)) = N3.frac (82076729171543225041027644765156469348866963989634188723889804677461109124568921566751816842256436128014506897090210448067126454343) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-10859944583689678862997922269077655636112726299019068851635432320977365685128428664987710539564594939897081167070505622911099 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (82076729171543225041027644765156469348866963989634188723889804677461109124568921566751816842256436128014506897090210448067126454343 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanH0) - (((-q11EdgeS003G007082P06AtanDown) * q11EdgeS003G007082P06AtanP6) / (13 : Rat))) = N3.frac (-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-10859944583689678862997922269077655636112726299019068851635432320977365685128428664987710539564594939897081167070505622911099 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (82076729171543225041027644765156469348866963989634188723889804677461109124568921566751816842256436128014506897090210448067126454343 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2666801192007538273828357863743306923757449864583203253064051668584106625127595697032795332420543992810967392912193830649847410723166028896506096953 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanH0) + (((-q11EdgeS003G007082P06AtanDown) * q11EdgeS003G007082P06AtanP6) / (13 : Rat))) = N3.frac (-2666801192007538273828357863743306923757449864583203253064051668584106625127595697032795332420543992810967392912193830649847410723166028896506096953) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-94062085943 : Int) * 137438953472 - (-11757760743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G007082P06AtanUp - q11EdgeS003G007082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2666801192007538273828357863743306923757449864583203253064051668584106625127595697032795332420543992810967392912193830649847410723166028896506096953 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanH0) + (((-q11EdgeS003G007082P06AtanDown) * q11EdgeS003G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P06AtanUp - q11EdgeS003G007082P06AtanDown)) = N3.frac (-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G007082P06AtanSeries.lo = N3.frac (-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dd307cbeb37febb8
  have hBridge53 : q11EdgeS003G007082P06AtanSeries.hi = N3.frac (-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_091568b317f994a9
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanH0) - (((-q11EdgeS003G007082P06AtanDown) * q11EdgeS003G007082P06AtanP6) / (13 : Rat))) = q11EdgeS003G007082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G007082P06AtanDown * q11EdgeS003G007082P06AtanH0) + (((-q11EdgeS003G007082P06AtanDown) * q11EdgeS003G007082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P06AtanUp - q11EdgeS003G007082P06AtanDown)) = q11EdgeS003G007082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c4afebbea7b8b616 : q11EdgeS003G007082P06AtanShifted.lo = N3.frac (475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_adb031f096c558ba : q11EdgeS003G007082P06AtanShifted.hi = N3.frac (475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanShifted_exact : atanS q11EdgeS003G007082P06AtanReduced = q11EdgeS003G007082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P06AtanReduced q11EdgeS003G007082P06AtanRatio q11EdgeS003G007082P06AtanIndex q11EdgeS003G007082P06AtanSeries q11EdgeS003G007082P06AtanShifted
    q11EdgeS003G007082P06AtanIndex_exact q11EdgeS003G007082P06AtanRatio_exact q11EdgeS003G007082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G007082P06AtanSeries.lo = N3.frac (-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dd307cbeb37febb8
  have hBridge9 : q11EdgeS003G007082P06AtanSeries.hi = N3.frac (-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_091568b317f994a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-2666801192007601472909819952026588515043919035064601880626323686909424020277197342086821250490150391709935930368012401820158170185211040583875941063 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G007082P06AtanSeries.lo) = N3.frac (475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-2666801191979117744022892922437061879550579062282890948296551458492631168511196481118673796434234725554542497243196827363602393375061804825012219193 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G007082P06AtanSeries.hi) = N3.frac (475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G007082P06AtanShifted.lo = N3.frac (475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c4afebbea7b8b616
  have hBridge21 : q11EdgeS003G007082P06AtanShifted.hi = N3.frac (475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_adb031f096c558ba
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G007082P06AtanSeries.lo) = q11EdgeS003G007082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G007082P06AtanSeries.hi) = q11EdgeS003G007082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G007082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2f2ea1fed4aa1d09 : q11EdgeS003G007082P06AtanPositive.lo = N3.frac (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_655f9e4a99763e44 : q11EdgeS003G007082P06AtanPositive.hi = N3.frac (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G007082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P06AtanPositive_exact : atanP q11EdgeS003G007082P06AtanMagnitude = q11EdgeS003G007082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P06AtanMagnitude q11EdgeS003G007082P06AtanReduced q11EdgeS003G007082P06AtanShifted q11EdgeS003G007082P06AtanPositive
    q11EdgeS003G007082P06AtanReduced_exact q11EdgeS003G007082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P06AtanMagnitude = N3.frac (2325549958783109594347) (374431041450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt7 : (1 : Int) * 374431041450000000000 < (2325549958783109594347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951118917333109594346 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P06AtanShifted.lo = N3.frac (475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c4afebbea7b8b616
  have hBridge24 : q11EdgeS003G007082P06AtanShifted.hi = N3.frac (475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_adb031f096c558ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (475737027228546960195018839018180567770805577825192863429582444438316116847085585276995131263739534601905612233414263282200258723832981170620911824337184604402199 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P06AtanShifted.hi) = N3.frac (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (475737027225830540121564512811319758447914385453617496286823201118523791426114555680680949338243683669765074846696783221701495451433098248521742060476543938219497 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P06AtanShifted.lo) = N3.frac (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P06AtanPositive.lo = N3.frac (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2f2ea1fed4aa1d09
  have hBridge46 : q11EdgeS003G007082P06AtanPositive.hi = N3.frac (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_655f9e4a99763e44
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P06AtanShifted.hi) = q11EdgeS003G007082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P06AtanShifted.lo) = q11EdgeS003G007082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P06AtanValue_exact : atanI q11EdgeS003G007082P06AtanArgument = q11EdgeS003G007082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P06AtanArgument q11EdgeS003G007082P06AtanMagnitude q11EdgeS003G007082P06AtanPositive q11EdgeS003G007082P06AtanValue
    q11EdgeS003G007082P06AtanMagnitude_exact q11EdgeS003G007082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P06AtanArgument = N3.frac (2325549958783109594347) (374431041450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (374431041450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374431041449999999999 rfl
  have hInt7 : (0 : Int) * 374431041450000000000 ≤ (2325549958783109594347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2325549958783109594347 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P06AtanPositive.lo = N3.frac (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2f2ea1fed4aa1d09
  have hBridge10 : q11EdgeS003G007082P06AtanPositive.hi = N3.frac (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_655f9e4a99763e44
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1551585557443 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2826091792297123040302585702595789665068436568079026488412698589718726821939543993590851386605694897522286515914991875021084730491328561900831526325380391481901056 rfl
  have hInt13 : (4205406530481783773043126699411611819142483475820909069374887698199213953703136304028780180367032528220899864842801698564424028788402077595030493307079450029346281 : Int) * 1099511627776 < ((1551585557443 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 154016753832397589211134644830586174216790960309603541275198249981015600697046378247171235661604242579133655872773656059488755507747874706144473674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P06AtanPositive.lo) = N3.frac (1551585557443) 1099511627776 := root129_rdn_cert (1551585557443 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1551585557445 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2832718719238090098203879572258279561409728557134731693785254863267018894606181611573965925861251747577138353419232362070229165562466044266586475450053384300658687 rfl
  have hInt17 : (4205406530484500193131481568349120231612943269929616315714073079160949429272546817823593074405711331012230515340855674325429892919740788172532530500935472878563863 : Int) * 1099511627776 ≤ (1551585557445 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 147389826891430531309840775168096277875498971253898335902641976432723528030408760264056696406047392524281818368533169010344320436610392340389524549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS003G007082P06AtanPositive.hi) = N3.frac (1551585557445) 1099511627776 := root129_rup_cert (1551585557445 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P06AtanValue.lo = N3.frac (1551585557443) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G007082P06AtanValue.hi = N3.frac (1551585557445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1551585557443 : Int) * 1099511627776 = (1551585557443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P06AtanPositive.lo) = q11EdgeS003G007082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1551585557445 : Int) * 1099511627776 = (1551585557445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P06AtanPositive.hi) = q11EdgeS003G007082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P06 : EV := ⟨⟨((-165800248037 : Rat) / 274877906944), ((-663200992145 : Rat) / 1099511627776)⟩, ⟨((739639421617 : Rat) / 2199023255552), ((739639421619 : Rat) / 2199023255552)⟩, ⟨((1551585557443 : Rat) / 1099511627776), ((1551585557445 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G007082P06AtU_exact : edge q11EdgeS003G007082P06U q11EdgeS003G007082Y = q11EdgeS003G007082P06 := by
  refine q11Edge082_exact q11EdgeS003G007082P06U q11EdgeS003G007082Y q11EdgeS003G007082P06LogArgument q11EdgeS003G007082P06AtanArgument q11EdgeS003G007082P06LogValue q11EdgeS003G007082P06AtanValue q11EdgeS003G007082P06
    q11EdgeS003G007082P06LogArgument_exact q11EdgeS003G007082P06AtanArgument_exact q11EdgeS003G007082P06LogValue_exact q11EdgeS003G007082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P06U = N3.frac (6976649876349328783041) (5048122173231326045000) := rfl
  have hBridge5 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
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
  have hInt17 : 0 < (5048122173231326045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5048122173231326044999 rfl
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (6976649876349328783041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976649876349328783041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P06LogValue.lo = N3.frac (739639421617) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G007082P06LogValue.hi = N3.frac (739639421619) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (739639421617 : Int) * (2199023255552 : Int) = (739639421617 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.lo) = N3.frac (739639421617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (739639421619 : Int) * (2199023255552 : Int) = (739639421619 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.hi) = N3.frac (739639421619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P06AtanValue.lo = N3.frac (1551585557443) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G007082P06AtanValue.hi = N3.frac (1551585557445) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((739639421617 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1459383833935 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1459383833935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6976649876349328783041 : Int) * (-1459383833935 : Int) * (2220187611160677581413173690368000 : Int) = (-2036322008913765424151644477659267 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2036322008913765424151644477659267) (2220187611160677581413173690368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (1551585557443 : Int) * (8672607856096396802395209728 : Int) = (2723258419557006042245390625 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P06AtanValue.lo) = N3.frac (2723258419557006042245390625) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2220187611160677581413173690368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2036322008913765424151644477659267 : Int) * 8672607856096396802395209728 + (2723258419557006042245390625 : Int) * 2220187611160677581413173690368000) * (2220187611160677581413173690368000 : Int) = (-1339167853507171877336824477659267 : Int) * 2220187611160677581413173690368000 * 8672607856096396802395209728 := rfl
  have hBridge57 : ((q11EdgeS003G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P06AtanValue.lo)) = N3.frac (-1339167853507171877336824477659267) (2220187611160677581413173690368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((739639421619 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1459383833933 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1459383833933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6976649876349328783041 : Int) * (-1459383833933 : Int) * (11100938055803387907065868451840000 : Int) = (-10181610044554873821005523730730253 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10181610044554873821005523730730253) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (1551585557445 : Int) * (8672607856096396802395209728 : Int) = (2723258419560516333258984375 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P06AtanValue.hi) = N3.frac (2723258419560516333258984375) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10181610044554873821005523730730253 : Int) * 8672607856096396802395209728 + (2723258419560516333258984375 : Int) * 11100938055803387907065868451840000) * (11100938055803387907065868451840000 : Int) = (-6695839267517412914434023730730253 : Int) * 11100938055803387907065868451840000 * 8672607856096396802395209728 := rfl
  have hBridge77 : ((q11EdgeS003G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P06AtanValue.hi)) = N3.frac (-6695839267517412914434023730730253) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2220187611160677581413173690368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-663200992148 : Int) * 2220187611160677581413173690368000 ≤ (-1339167853507171877336824477659267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1496948496336150111566545769463808 rfl
  have hInt80 : (-1339167853507171877336824477659267 : Int) * 1099511627776 < ((-663200992148 : Int)+1) * 2220187611160677581413173690368000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723239114824527469846627920904191 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P06AtanValue.lo))) = N3.frac (-663200992148) 1099511627776 := root129_rdn_cert (-663200992148 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11100938055803387907065868451840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-663200992145 : Int)-1) * 11100938055803387907065868451840000 < (-6695839267517412914434023730730253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5564977100504763100776230050332671 rfl
  have hInt84 : (-6695839267517412914434023730730253 : Int) * 1099511627776 ≤ (-663200992145 : Int) * 11100938055803387907065868451840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5535960955298624806289638401507328 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P06AtanValue.hi))) = N3.frac (-663200992145) 1099511627776 := root129_rup_cert (-663200992145 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P06.g.lo = N3.frac (-165800248037) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-663200992148 : Int) * 274877906944 = (-165800248037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P06AtanValue.lo))) = q11EdgeS003G007082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P06.g.hi = N3.frac (-663200992145) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-663200992145 : Int) * 1099511627776 = (-663200992145 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P06AtanValue.hi))) = q11EdgeS003G007082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P06.l.lo = N3.frac (739639421617) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (739639421617 : Int) * 2199023255552 = (739639421617 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.lo) = q11EdgeS003G007082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P06.l.hi = N3.frac (739639421619) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (739639421619 : Int) * 2199023255552 = (739639421619 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P06LogValue.hi) = q11EdgeS003G007082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P06.a.lo = N3.frac (1551585557443) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1551585557443 : Int) * 1099511627776 = (1551585557443 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G007082P06AtanValue.lo = q11EdgeS003G007082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P06.a.hi = N3.frac (1551585557445) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1551585557445 : Int) * 1099511627776 = (1551585557445 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G007082P06AtanValue.hi = q11EdgeS003G007082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P06_exact : edge (q11EdgeS003G007082X - pinnedEdge 6) q11EdgeS003G007082Y = q11EdgeS003G007082P06 := by
  rw [q11EdgeS003G007082P06U_exact]
  exact q11EdgeS003G007082P06AtU_exact

end Li2Lean.P0.Q11Data
end
