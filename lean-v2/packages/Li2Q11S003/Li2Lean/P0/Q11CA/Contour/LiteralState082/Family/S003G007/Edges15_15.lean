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
def q11EdgeS003G007082E2U : Rat := ((1928527703118002738041 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082E2LogArgument : Rat := ((4981006544905583870620265545831172868517681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082E2AtanArgument : Rat := ((1928527703118002738041 : Rat) / 1123293124350000000000)
theorem q11EdgeS003G007082E2U_exact : q11EdgeS003G007082X - 2 = q11EdgeS003G007082E2U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 1 - (2 : Int) * 5048122173231326045000) * (5048122173231326045000 : Int) = (1928527703118002738041 : Int) * 5048122173231326045000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082X - (2 : Rat)) = N3.frac (1928527703118002738041) (5048122173231326045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082E2U = N3.frac (1928527703118002738041) (5048122173231326045000) := rfl
  have hInt9 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1928527703118002738041 : Int) * 5048122173231326045000 = (1928527703118002738041 : Int) * 5048122173231326045000 := rfl
  have hBridge12 : (q11EdgeS003G007082X - (2 : Rat)) = q11EdgeS003G007082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082E2LogArgument_exact : q11EdgeS003G007082E2U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082E2LogArgument := by
  have hBridge1 : q11EdgeS003G007082E2U = N3.frac (1928527703118002738041) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928527703118002738041 : Int) * (1928527703118002738041 : Int) * (25483537475869766202967303309095342025000000 : Int) = (3719219101693599307697765545831172868517681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082E2U * q11EdgeS003G007082E2U) = N3.frac (3719219101693599307697765545831172868517681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2U ^ 2) = (q11EdgeS003G007082E2U * q11EdgeS003G007082E2U) := pow_two q11EdgeS003G007082E2U
  have hBridge8 : (q11EdgeS003G007082E2U ^ 2) = N3.frac (3719219101693599307697765545831172868517681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3719219101693599307697765545831172868517681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (4981006544905583870620265545831172868517681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082E2U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (4981006544905583870620265545831172868517681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082E2LogArgument = N3.frac (4981006544905583870620265545831172868517681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4981006544905583870620265545831172868517681 : Int) * 25483537475869766202967303309095342025000000 = (4981006544905583870620265545831172868517681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082E2U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082E2AtanArgument_exact : q11EdgeS003G007082E2U / q11EdgeS003G007082Y = q11EdgeS003G007082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G007082E2U = N3.frac (1928527703118002738041) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1928527703118002738041 : Int) * 1009624434646265209 * (1123293124350000000000 : Int) = (1928527703118002738041 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082E2U / q11EdgeS003G007082Y) = N3.frac (1928527703118002738041) (1123293124350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082E2AtanArgument = N3.frac (1928527703118002738041) (1123293124350000000000) := rfl
  have hInt10 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1928527703118002738041 : Int) * 1123293124350000000000 = (1928527703118002738041 : Int) * 1123293124350000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082E2U / q11EdgeS003G007082Y) = q11EdgeS003G007082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082E2LogK : Int := -2
def q11EdgeS003G007082E2LogDown : Rat := ((214910297259 : Rat) / 274877906944)
def q11EdgeS003G007082E2LogUp : Rat := ((859641189037 : Rat) / 1099511627776)
def q11EdgeS003G007082E2LogY : Rat := ((-59967609685 : Rat) / 489788204203)
theorem q11EdgeS003G007082E2LogK_exact : logRed q11EdgeS003G007082E2LogArgument = q11EdgeS003G007082E2LogK := by
  have hBridge1 : q11EdgeS003G007082E2LogArgument = N3.frac (4981006544905583870620265545831172868517681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9118143369588892065508757599026781515807279 : Int) * 4981006544905583870620265545831172868517681 + (1782230267062230216580851624558001037350672 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082E2LogArgument.num = (4981006544905583870620265545831172868517681 : Int) ∧ q11EdgeS003G007082E2LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (-9118143369588892065508757599026781515807279) (1782230267062230216580851624558001037350672) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4981006544905583870620265545831172868517681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4981006544905583870620265545831172868517681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4981006544905583870620265545831172868517681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3185442184483720775370912913636917753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4981006544905583870620265545831172868517681 : Int) * 8 * (3185442184483720775370912913636917753125000 : Int) = (4981006544905583870620265545831172868517681 : Int) * 25483537475869766202967303309095342025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G007082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4981006544905583870620265545831172868517681) (3185442184483720775370912913636917753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3185442184483720775370912913636917753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3185442184483720775370912913636917753124999 rfl
  have hInt42 : (4 : Int) * 3185442184483720775370912913636917753125000 < (4981006544905583870620265545831172868517681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2201250896781868510377144982945847593053042 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G007082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G007082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4981006544905583870620265545831172868517681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G007082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G007082E2LogDown_exact : rdn (q11EdgeS003G007082E2LogArgument / pow2z q11EdgeS003G007082E2LogK) = q11EdgeS003G007082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G007082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G007082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G007082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G007082E2LogArgument = N3.frac (4981006544905583870620265545831172868517681) (25483537475869766202967303309095342025000000) := rfl
  have hInt11 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4981006544905583870620265545831172868517681 : Int) * 4 * (6370884368967441550741825827273835506250000 : Int) = (4981006544905583870620265545831172868517681 : Int) * 25483537475869766202967303309095342025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082E2LogArgument / pow2z q11EdgeS003G007082E2LogK) = N3.frac (4981006544905583870620265545831172868517681) (6370884368967441550741825827273835506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6370884368967441550741825827273835506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (859641189036 : Int) * 6370884368967441550741825827273835506250000 ≤ (4981006544905583870620265545831172868517681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010167566843871054907698582097651071707456 rfl
  have hInt19 : (4981006544905583870620265545831172868517681 : Int) * 1099511627776 < ((859641189036 : Int)+1) * 6370884368967441550741825827273835506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4360716802123570495834127245176184434542543 rfl
  have hBridge20 : (rdn (q11EdgeS003G007082E2LogArgument / pow2z q11EdgeS003G007082E2LogK)) = N3.frac (859641189036) 1099511627776 := root129_rdn_cert (859641189036 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G007082E2LogDown = N3.frac (214910297259) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (859641189036 : Int) * 274877906944 = (214910297259 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G007082E2LogArgument / pow2z q11EdgeS003G007082E2LogK)) = q11EdgeS003G007082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G007082E2LogUp_exact : rup (q11EdgeS003G007082E2LogArgument / pow2z q11EdgeS003G007082E2LogK) = q11EdgeS003G007082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G007082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G007082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G007082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G007082E2LogArgument = N3.frac (4981006544905583870620265545831172868517681) (25483537475869766202967303309095342025000000) := rfl
  have hInt18 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4981006544905583870620265545831172868517681 : Int) * 4 * (6370884368967441550741825827273835506250000 : Int) = (4981006544905583870620265545831172868517681 : Int) * 25483537475869766202967303309095342025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G007082E2LogArgument / pow2z q11EdgeS003G007082E2LogK) = N3.frac (4981006544905583870620265545831172868517681) (6370884368967441550741825827273835506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6370884368967441550741825827273835506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((859641189037 : Int)-1) * 6370884368967441550741825827273835506250000 < (4981006544905583870620265545831172868517681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010167566843871054907698582097651071707455 rfl
  have hInt26 : (4981006544905583870620265545831172868517681 : Int) * 1099511627776 ≤ (859641189037 : Int) * 6370884368967441550741825827273835506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4360716802123570495834127245176184434542544 rfl
  have hBridge27 : (rup (q11EdgeS003G007082E2LogArgument / pow2z q11EdgeS003G007082E2LogK)) = N3.frac (859641189037) 1099511627776 := root129_rup_cert (859641189037 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G007082E2LogUp = N3.frac (859641189037) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (859641189037 : Int) * 1099511627776 = (859641189037 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G007082E2LogArgument / pow2z q11EdgeS003G007082E2LogK)) = q11EdgeS003G007082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G007082E2LogY_exact : logCoordinate q11EdgeS003G007082E2LogDown = q11EdgeS003G007082E2LogY := by
  have hBridge1 : q11EdgeS003G007082E2LogDown = N3.frac (214910297259) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((214910297259 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-59967609685 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082E2LogDown - (1 : Rat)) = N3.frac (-59967609685) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((214910297259 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (489788204203 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082E2LogDown + (1 : Rat)) = N3.frac (489788204203) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-59967609685 : Int) * 274877906944 * (489788204203 : Int) = (-59967609685 : Int) * 274877906944 * (489788204203 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082E2LogDown - (1 : Rat)) / (q11EdgeS003G007082E2LogDown + (1 : Rat))) = N3.frac (-59967609685) (489788204203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082E2LogDown = ((q11EdgeS003G007082E2LogDown - (1 : Rat)) / (q11EdgeS003G007082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082E2LogDown = N3.frac (-59967609685) (489788204203) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt23 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-59967609685 : Int) * 489788204203 = (-59967609685 : Int) * 489788204203 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082E2LogDown = q11EdgeS003G007082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082E2LogH0 : Rat := ((553351101731963716657173690293047698103977389484630486738737048180017036061636795046872709462737054174341570192225179932 : Rat) / 550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957)
def q11EdgeS003G007082E2LogH1 : Rat := ((771985621917182775819842141480984970678249528315208969130181861081288498721872742486002071734631 : Rat) / 2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373)
def q11EdgeS003G007082E2LogH2 : Rat := ((9670812398018748967113099676595011824359402950172958933634861223891723872 : Rat) / 47835813998874317630440232615734445037533523803414219192316920352733799985)
def q11EdgeS003G007082E2LogH3 : Rat := ((5764533168454573173364270904272687459273532646719 : Rat) / 39881044213269419634076082902536135787172447280933)
def q11EdgeS003G007082E2LogH4 : Rat := ((2671182362642388447710324 : Rat) / 23749356012663563059655691)
def q11EdgeS003G007082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082E2LogP1 : Rat := ((3596114211332505799225 : Rat) / 239892484976399626865209)
def q11EdgeS003G007082E2LogP2 : Rat := ((12932037420947610180776430679468256010600625 : Rat) / 57548404348152120684092471720831364772254613681)
def q11EdgeS003G007082E2LogP3 : Rat := ((46505083550953467495838194260304995177226476470803545887909515625 : Rat) / 13805429725504853572998624131525092362924537894203237862140525354324329)
def q11EdgeS003G007082E2LogP4 : Rat := ((167237591856789317035645497456550164494914115715777218034457212624612362632373250390625 : Rat) / 3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761)
def q11EdgeS003G007082E2LogP5 : Rat := ((601405480745225408965675250565043615520111205906691527177565706815411404701375307928880656151520809072265625 : Rat) / 794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049)
def q11EdgeS003G007082E2LogP6 : Rat := ((2162722796081162773613238102978848455387624024086898731457419765684872800092698354754959424129061492800295979349089187422119140625 : Rat) / 190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241)
theorem q11EdgeS003G007082E2LogH6_exact : hsum (q11EdgeS003G007082E2LogY ^ 2) 6 0 = q11EdgeS003G007082E2LogH6 := by
  have hBridge1 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt2 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge6 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge8 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082E2LogH5_exact : hsum (q11EdgeS003G007082E2LogY ^ 2) 5 1 = q11EdgeS003G007082E2LogH5 := by
  have hBridge1 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt2 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge6 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge8 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3596114211332505799225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239892484976399626865209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH6)) = q11EdgeS003G007082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 5 0 q11EdgeS003G007082E2LogH6 q11EdgeS003G007082E2LogH5 q11EdgeS003G007082E2LogH6_exact hBridge32
theorem q11EdgeS003G007082E2LogH4_exact : hsum (q11EdgeS003G007082E2LogY ^ 2) 4 2 = q11EdgeS003G007082E2LogH4 := by
  have hBridge1 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt2 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge6 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge8 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E2LogH4 = N3.frac (2671182362642388447710324) (23749356012663563059655691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2638817334740395895517299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3596114211332505799225 : Int) * (1 : Int) * (2638817334740395895517299 : Int) = (3596114211332505799225 : Int) * 239892484976399626865209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH5) = N3.frac (3596114211332505799225) (2638817334740395895517299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2638817334740395895517299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23749356012663563059655691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2638817334740395895517299 + (3596114211332505799225 : Int) * 9) * (23749356012663563059655691 : Int) = (2671182362642388447710324 : Int) * 9 * 2638817334740395895517299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH5)) = N3.frac (2671182362642388447710324) (23749356012663563059655691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23749356012663563059655691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23749356012663563059655691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2671182362642388447710324 : Int) * 23749356012663563059655691 = (2671182362642388447710324 : Int) * 23749356012663563059655691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH5)) = q11EdgeS003G007082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 4 1 q11EdgeS003G007082E2LogH5 q11EdgeS003G007082E2LogH4 q11EdgeS003G007082E2LogH5_exact hBridge32
theorem q11EdgeS003G007082E2LogH3_exact : hsum (q11EdgeS003G007082E2LogY ^ 2) 3 3 = q11EdgeS003G007082E2LogH3 := by
  have hBridge1 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt2 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge6 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge8 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E2LogH3 = N3.frac (5764533168454573173364270904272687459273532646719) (39881044213269419634076082902536135787172447280933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E2LogH4 = N3.frac (2671182362642388447710324) (23749356012663563059655691) := rfl
  have hInt19 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23749356012663563059655691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5697292030467059947725154700362305112453206754419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3596114211332505799225 : Int) * (2671182362642388447710324 : Int) * (5697292030467059947725154700362305112453206754419 : Int) = (9605876855359032234159457701483192402903698900 : Int) * 239892484976399626865209 * 23749356012663563059655691 := rfl
  have hBridge23 : ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH4) = N3.frac (9605876855359032234159457701483192402903698900) (5697292030467059947725154700362305112453206754419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5697292030467059947725154700362305112453206754419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39881044213269419634076082902536135787172447280933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5697292030467059947725154700362305112453206754419 + (9605876855359032234159457701483192402903698900 : Int) * 7) * (39881044213269419634076082902536135787172447280933 : Int) = (5764533168454573173364270904272687459273532646719 : Int) * 7 * 5697292030467059947725154700362305112453206754419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH4)) = N3.frac (5764533168454573173364270904272687459273532646719) (39881044213269419634076082902536135787172447280933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39881044213269419634076082902536135787172447280933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39881044213269419634076082902536135787172447280933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5764533168454573173364270904272687459273532646719 : Int) * 39881044213269419634076082902536135787172447280933 = (5764533168454573173364270904272687459273532646719 : Int) * 39881044213269419634076082902536135787172447280933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH4)) = q11EdgeS003G007082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 3 2 q11EdgeS003G007082E2LogH4 q11EdgeS003G007082E2LogH3 q11EdgeS003G007082E2LogH4_exact hBridge32
theorem q11EdgeS003G007082E2LogH2_exact : hsum (q11EdgeS003G007082E2LogY ^ 2) 2 4 = q11EdgeS003G007082E2LogH2 := by
  have hBridge1 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt2 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge6 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge8 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E2LogH2 = N3.frac (9670812398018748967113099676595011824359402950172958933634861223891723872) (47835813998874317630440232615734445037533523803414219192316920352733799985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E2LogH3 = N3.frac (5764533168454573173364270904272687459273532646719) (39881044213269419634076082902536135787172447280933) := rfl
  have hInt19 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39881044213269419634076082902536135787172447280933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9567162799774863526088046523146889007506704760682843838463384070546759997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3596114211332505799225 : Int) * (5764533168454573173364270904272687459273532646719 : Int) * (9567162799774863526088046523146889007506704760682843838463384070546759997 : Int) = (20729919648777088205010630689624563370539637898023019034295430668992775 : Int) * 239892484976399626865209 * 39881044213269419634076082902536135787172447280933 := rfl
  have hBridge23 : ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH3) = N3.frac (20729919648777088205010630689624563370539637898023019034295430668992775) (9567162799774863526088046523146889007506704760682843838463384070546759997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9567162799774863526088046523146889007506704760682843838463384070546759997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47835813998874317630440232615734445037533523803414219192316920352733799985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9567162799774863526088046523146889007506704760682843838463384070546759997 + (20729919648777088205010630689624563370539637898023019034295430668992775 : Int) * 5) * (47835813998874317630440232615734445037533523803414219192316920352733799985 : Int) = (9670812398018748967113099676595011824359402950172958933634861223891723872 : Int) * 5 * 9567162799774863526088046523146889007506704760682843838463384070546759997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH3)) = N3.frac (9670812398018748967113099676595011824359402950172958933634861223891723872) (47835813998874317630440232615734445037533523803414219192316920352733799985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47835813998874317630440232615734445037533523803414219192316920352733799985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47835813998874317630440232615734445037533523803414219192316920352733799985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9670812398018748967113099676595011824359402950172958933634861223891723872 : Int) * 47835813998874317630440232615734445037533523803414219192316920352733799985 = (9670812398018748967113099676595011824359402950172958933634861223891723872 : Int) * 47835813998874317630440232615734445037533523803414219192316920352733799985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH3)) = q11EdgeS003G007082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 2 3 q11EdgeS003G007082E2LogH3 q11EdgeS003G007082E2LogH2 q11EdgeS003G007082E2LogH3_exact hBridge32
theorem q11EdgeS003G007082E2LogH1_exact : hsum (q11EdgeS003G007082E2LogY ^ 2) 1 5 = q11EdgeS003G007082E2LogH1 := by
  have hBridge1 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt2 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge6 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge8 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E2LogH1 = N3.frac (771985621917182775819842141480984970678249528315208969130181861081288498721872742486002071734631) (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E2LogH2 = N3.frac (9670812398018748967113099676595011824359402950172958933634861223891723872) (47835813998874317630440232615734445037533523803414219192316920352733799985) := rfl
  have hInt19 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47835813998874317630440232615734445037533523803414219192316920352733799985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3596114211332505799225 : Int) * (9670812398018748967113099676595011824359402950172958933634861223891723872 : Int) * (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 : Int) = (6955469179929162522127050464621482112445039670779850226150962578892248841391844860584474319840 : Int) * 239892484976399626865209 * 47835813998874317630440232615734445037533523803414219192316920352733799985 := rfl
  have hBridge23 : ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH2) = N3.frac (6955469179929162522127050464621482112445039670779850226150962578892248841391844860584474319840) (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 + (6955469179929162522127050464621482112445039670779850226150962578892248841391844860584474319840 : Int) * 3) * (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 : Int) = (771985621917182775819842141480984970678249528315208969130181861081288498721872742486002071734631 : Int) * 3 * 2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH2)) = N3.frac (771985621917182775819842141480984970678249528315208969130181861081288498721872742486002071734631) (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (771985621917182775819842141480984970678249528315208969130181861081288498721872742486002071734631 : Int) * 2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 = (771985621917182775819842141480984970678249528315208969130181861081288498721872742486002071734631 : Int) * 2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH2)) = q11EdgeS003G007082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 1 4 q11EdgeS003G007082E2LogH2 q11EdgeS003G007082E2LogH1 q11EdgeS003G007082E2LogH2_exact hBridge32
theorem q11EdgeS003G007082E2LogH0_exact : hsum (q11EdgeS003G007082E2LogY ^ 2) 0 6 = q11EdgeS003G007082E2LogH0 := by
  have hBridge1 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt2 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge6 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge8 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E2LogH0 = N3.frac (553351101731963716657173690293047698103977389484630486738737048180017036061636795046872709462737054174341570192225179932) (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E2LogH1 = N3.frac (771985621917182775819842141480984970678249528315208969130181861081288498721872742486002071734631) (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373) := rfl
  have hInt19 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3596114211332505799225 : Int) * (771985621917182775819842141480984970678249528315208969130181861081288498721872742486002071734631 : Int) * (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 : Int) = (2776148465920743741415943036390823255199941870193954411060135125652368869233013660747772205969398692178270262765460975 : Int) * 239892484976399626865209 * 2295090458211760839893145273049090465697413465933287356712092695507188749641442692876252792244373 := rfl
  have hBridge23 : ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH1) = N3.frac (2776148465920743741415943036390823255199941870193954411060135125652368869233013660747772205969398692178270262765460975) (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 + (2776148465920743741415943036390823255199941870193954411060135125652368869233013660747772205969398692178270262765460975 : Int) * 1) * (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 : Int) = (553351101731963716657173690293047698103977389484630486738737048180017036061636795046872709462737054174341570192225179932 : Int) * 1 * 550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH1)) = N3.frac (553351101731963716657173690293047698103977389484630486738737048180017036061636795046872709462737054174341570192225179932) (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (553351101731963716657173690293047698103977389484630486738737048180017036061636795046872709462737054174341570192225179932 : Int) * 550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 = (553351101731963716657173690293047698103977389484630486738737048180017036061636795046872709462737054174341570192225179932 : Int) * 550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082E2LogY ^ 2) * q11EdgeS003G007082E2LogH1)) = q11EdgeS003G007082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 0 5 q11EdgeS003G007082E2LogH1 q11EdgeS003G007082E2LogH0 q11EdgeS003G007082E2LogH1_exact hBridge32
theorem q11EdgeS003G007082E2LogP0_exact : (q11EdgeS003G007082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082E2LogP0 := by
  have hBridge1 : q11EdgeS003G007082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082E2LogP1_exact : (q11EdgeS003G007082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082E2LogP1 := by
  have hBridge1 : q11EdgeS003G007082E2LogP1 = N3.frac (3596114211332505799225) (239892484976399626865209) := rfl
  have hBridge2 : q11EdgeS003G007082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt4 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge8 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge10 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3596114211332505799225 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 1 * 239892484976399626865209 := rfl
  have hBridge15 : (q11EdgeS003G007082E2LogP0 * (q11EdgeS003G007082E2LogY ^ 2)) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3596114211332505799225 : Int) * 239892484976399626865209 = (3596114211332505799225 : Int) * 239892484976399626865209 := rfl
  have hBridge19 : (q11EdgeS003G007082E2LogP0 * (q11EdgeS003G007082E2LogY ^ 2)) = q11EdgeS003G007082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 0 q11EdgeS003G007082E2LogP0 q11EdgeS003G007082E2LogP1 q11EdgeS003G007082E2LogP0_exact hBridge19
theorem q11EdgeS003G007082E2LogP2_exact : (q11EdgeS003G007082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082E2LogP2 := by
  have hBridge1 : q11EdgeS003G007082E2LogP2 = N3.frac (12932037420947610180776430679468256010600625) (57548404348152120684092471720831364772254613681) := rfl
  have hBridge2 : q11EdgeS003G007082E2LogP1 = N3.frac (3596114211332505799225) (239892484976399626865209) := rfl
  have hBridge3 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt4 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge8 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge10 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge9.trans hBridge8
  have hInt11 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57548404348152120684092471720831364772254613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3596114211332505799225 : Int) * (3596114211332505799225 : Int) * (57548404348152120684092471720831364772254613681 : Int) = (12932037420947610180776430679468256010600625 : Int) * 239892484976399626865209 * 239892484976399626865209 := rfl
  have hBridge15 : (q11EdgeS003G007082E2LogP1 * (q11EdgeS003G007082E2LogY ^ 2)) = N3.frac (12932037420947610180776430679468256010600625) (57548404348152120684092471720831364772254613681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57548404348152120684092471720831364772254613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57548404348152120684092471720831364772254613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12932037420947610180776430679468256010600625 : Int) * 57548404348152120684092471720831364772254613681 = (12932037420947610180776430679468256010600625 : Int) * 57548404348152120684092471720831364772254613681 := rfl
  have hBridge19 : (q11EdgeS003G007082E2LogP1 * (q11EdgeS003G007082E2LogY ^ 2)) = q11EdgeS003G007082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 1 q11EdgeS003G007082E2LogP1 q11EdgeS003G007082E2LogP2 q11EdgeS003G007082E2LogP1_exact hBridge19
theorem q11EdgeS003G007082E2LogP3_exact : (q11EdgeS003G007082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082E2LogP3 := by
  have hBridge1 : q11EdgeS003G007082E2LogP3 = N3.frac (46505083550953467495838194260304995177226476470803545887909515625) (13805429725504853572998624131525092362924537894203237862140525354324329) := rfl
  have hBridge2 : q11EdgeS003G007082E2LogP2 = N3.frac (12932037420947610180776430679468256010600625) (57548404348152120684092471720831364772254613681) := rfl
  have hBridge3 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt4 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge8 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge10 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge9.trans hBridge8
  have hInt11 : (57548404348152120684092471720831364772254613681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13805429725504853572998624131525092362924537894203237862140525354324329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12932037420947610180776430679468256010600625 : Int) * (3596114211332505799225 : Int) * (13805429725504853572998624131525092362924537894203237862140525354324329 : Int) = (46505083550953467495838194260304995177226476470803545887909515625 : Int) * 57548404348152120684092471720831364772254613681 * 239892484976399626865209 := rfl
  have hBridge15 : (q11EdgeS003G007082E2LogP2 * (q11EdgeS003G007082E2LogY ^ 2)) = N3.frac (46505083550953467495838194260304995177226476470803545887909515625) (13805429725504853572998624131525092362924537894203237862140525354324329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13805429725504853572998624131525092362924537894203237862140525354324329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13805429725504853572998624131525092362924537894203237862140525354324329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46505083550953467495838194260304995177226476470803545887909515625 : Int) * 13805429725504853572998624131525092362924537894203237862140525354324329 = (46505083550953467495838194260304995177226476470803545887909515625 : Int) * 13805429725504853572998624131525092362924537894203237862140525354324329 := rfl
  have hBridge19 : (q11EdgeS003G007082E2LogP2 * (q11EdgeS003G007082E2LogY ^ 2)) = q11EdgeS003G007082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 2 q11EdgeS003G007082E2LogP2 q11EdgeS003G007082E2LogP3 q11EdgeS003G007082E2LogP2_exact hBridge19
theorem q11EdgeS003G007082E2LogP4_exact : (q11EdgeS003G007082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082E2LogP4 := by
  have hBridge1 : q11EdgeS003G007082E2LogP4 = N3.frac (167237591856789317035645497456550164494914115715777218034457212624612362632373250390625) (3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761) := rfl
  have hBridge2 : q11EdgeS003G007082E2LogP3 = N3.frac (46505083550953467495838194260304995177226476470803545887909515625) (13805429725504853572998624131525092362924537894203237862140525354324329) := rfl
  have hBridge3 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt4 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge8 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge10 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge9.trans hBridge8
  have hInt11 : (13805429725504853572998624131525092362924537894203237862140525354324329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46505083550953467495838194260304995177226476470803545887909515625 : Int) * (3596114211332505799225 : Int) * (3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761 : Int) = (167237591856789317035645497456550164494914115715777218034457212624612362632373250390625 : Int) * 13805429725504853572998624131525092362924537894203237862140525354324329 * 239892484976399626865209 := rfl
  have hBridge15 : (q11EdgeS003G007082E2LogP3 * (q11EdgeS003G007082E2LogY ^ 2)) = N3.frac (167237591856789317035645497456550164494914115715777218034457212624612362632373250390625) (3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167237591856789317035645497456550164494914115715777218034457212624612362632373250390625 : Int) * 3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761 = (167237591856789317035645497456550164494914115715777218034457212624612362632373250390625 : Int) * 3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761 := rfl
  have hBridge19 : (q11EdgeS003G007082E2LogP3 * (q11EdgeS003G007082E2LogY ^ 2)) = q11EdgeS003G007082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 3 q11EdgeS003G007082E2LogP3 q11EdgeS003G007082E2LogP4 q11EdgeS003G007082E2LogP3_exact hBridge19
theorem q11EdgeS003G007082E2LogP5_exact : (q11EdgeS003G007082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082E2LogP5 := by
  have hBridge1 : q11EdgeS003G007082E2LogP5 = N3.frac (601405480745225408965675250565043615520111205906691527177565706815411404701375307928880656151520809072265625) (794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049) := rfl
  have hBridge2 : q11EdgeS003G007082E2LogP4 = N3.frac (167237591856789317035645497456550164494914115715777218034457212624612362632373250390625) (3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761) := rfl
  have hBridge3 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt4 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge8 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge10 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge9.trans hBridge8
  have hInt11 : (3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167237591856789317035645497456550164494914115715777218034457212624612362632373250390625 : Int) * (3596114211332505799225 : Int) * (794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049 : Int) = (601405480745225408965675250565043615520111205906691527177565706815411404701375307928880656151520809072265625 : Int) * 3311818843018413910379719008728846270847638478980212635948185707802581168313770119590552369761 * 239892484976399626865209 := rfl
  have hBridge15 : (q11EdgeS003G007082E2LogP4 * (q11EdgeS003G007082E2LogY ^ 2)) = N3.frac (601405480745225408965675250565043615520111205906691527177565706815411404701375307928880656151520809072265625) (794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601405480745225408965675250565043615520111205906691527177565706815411404701375307928880656151520809072265625 : Int) * 794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049 = (601405480745225408965675250565043615520111205906691527177565706815411404701375307928880656151520809072265625 : Int) * 794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049 := rfl
  have hBridge19 : (q11EdgeS003G007082E2LogP4 * (q11EdgeS003G007082E2LogY ^ 2)) = q11EdgeS003G007082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 4 q11EdgeS003G007082E2LogP4 q11EdgeS003G007082E2LogP5 q11EdgeS003G007082E2LogP4_exact hBridge19
theorem q11EdgeS003G007082E2LogP6_exact : (q11EdgeS003G007082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082E2LogP6 := by
  have hBridge1 : q11EdgeS003G007082E2LogP6 = N3.frac (2162722796081162773613238102978848455387624024086898731457419765684872800092698354754959424129061492800295979349089187422119140625) (190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241) := rfl
  have hBridge2 : q11EdgeS003G007082E2LogP5 = N3.frac (601405480745225408965675250565043615520111205906691527177565706815411404701375307928880656151520809072265625) (794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049) := rfl
  have hBridge3 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hInt4 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge8 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge10 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge9.trans hBridge8
  have hInt11 : (794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601405480745225408965675250565043615520111205906691527177565706815411404701375307928880656151520809072265625 : Int) * (3596114211332505799225 : Int) * (190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241 : Int) = (2162722796081162773613238102978848455387624024086898731457419765684872800092698354754959424129061492800295979349089187422119140625 : Int) * 794480452043352053269491698783054653461439318346950263099100884638332853091491748031926316387832114692876334674545049 * 239892484976399626865209 := rfl
  have hBridge15 : (q11EdgeS003G007082E2LogP5 * (q11EdgeS003G007082E2LogY ^ 2)) = N3.frac (2162722796081162773613238102978848455387624024086898731457419765684872800092698354754959424129061492800295979349089187422119140625) (190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2162722796081162773613238102978848455387624024086898731457419765684872800092698354754959424129061492800295979349089187422119140625 : Int) * 190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241 = (2162722796081162773613238102978848455387624024086898731457419765684872800092698354754959424129061492800295979349089187422119140625 : Int) * 190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241 := rfl
  have hBridge19 : (q11EdgeS003G007082E2LogP5 * (q11EdgeS003G007082E2LogY ^ 2)) = q11EdgeS003G007082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2LogY ^ 2) 5 q11EdgeS003G007082E2LogP5 q11EdgeS003G007082E2LogP6 q11EdgeS003G007082E2LogP5_exact hBridge19
def q11EdgeS003G007082E2LogPositive : QI := ⟨((-1794843513939 : Rat) / 1099511627776), ((-1794843513931 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082E2LogPositive_exact : logPos q11EdgeS003G007082E2LogArgument q11EdgeS003G007082E2LogK = q11EdgeS003G007082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082E2LogArgument q11EdgeS003G007082E2LogK q11EdgeS003G007082E2LogDown q11EdgeS003G007082E2LogUp q11EdgeS003G007082E2LogY q11EdgeS003G007082E2LogH0 q11EdgeS003G007082E2LogP6 q11EdgeS003G007082E2LogPositive
    q11EdgeS003G007082E2LogDown_exact q11EdgeS003G007082E2LogUp_exact q11EdgeS003G007082E2LogY_exact q11EdgeS003G007082E2LogH0_exact q11EdgeS003G007082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E2LogDown = N3.frac (214910297259) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G007082E2LogUp = N3.frac (859641189037) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082E2LogY = N3.frac (-59967609685) (489788204203) := rfl
  have hBridge7 : q11EdgeS003G007082E2LogH0 = N3.frac (553351101731963716657173690293047698103977389484630486738737048180017036061636795046872709462737054174341570192225179932) (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957) := rfl
  have hBridge8 : q11EdgeS003G007082E2LogP6 = N3.frac (2162722796081162773613238102978848455387624024086898731457419765684872800092698354754959424129061492800295979349089187422119140625) (190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (214910297259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214910297258 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (489788204203 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489788204202 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-59967609685 : Int) * 1 < (0 : Int) * 489788204203 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59967609684 rfl
  have hBridge16 : q11EdgeS003G007082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082E2LogY) = N3.frac (59967609685) (489788204203) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-59967609685) (489788204203))
  have hInt18 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-59967609685 : Int) * (553351101731963716657173690293047698103977389484630486738737048180017036061636795046872709462737054174341570192225179932 : Int) * (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 : Int) = (-33183142887427127649079324814744557628987030638679544335200151875108301235194804927605203920939821716513615223157390011791070841420 : Int) * 489788204203 * 550574953266042972915757747256656874848777447614436532327676913054364667192403781386124937256767655482163299929459718957 := rfl
  have hBridge22 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0) = N3.frac (-33183142887427127649079324814744557628987030638679544335200151875108301235194804927605203920939821716513615223157390011791070841420) (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33183142887427127649079324814744557628987030638679544335200151875108301235194804927605203920939821716513615223157390011791070841420 : Int) * (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 : Int) = (-66366285774854255298158649629489115257974061277359088670400303750216602470389609855210407841879643433027230446314780023582141682840 : Int) * 1 * 269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) = N3.frac (-66366285774854255298158649629489115257974061277359088670400303750216602470389609855210407841879643433027230446314780023582141682840) (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93348679916235225774722667163889957926117371189199801733142631787897686949498639533927106095770152662426501064046667775525061287037354697016748781112923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59967609685 : Int) * (2162722796081162773613238102978848455387624024086898731457419765684872800092698354754959424129061492800295979349089187422119140625 : Int) * (93348679916235225774722667163889957926117371189199801733142631787897686949498639533927106095770152662426501064046667775525061287037354697016748781112923 : Int) = (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125 : Int) * 489788204203 * 190589889905853016672150203069087116485746738283213561961672475700697304629772355019973731394142528572238885042405337536297174211180121300241 := rfl
  have hBridge32 : ((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) = N3.frac (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125) (93348679916235225774722667163889957926117371189199801733142631787897686949498639533927106095770152662426501064046667775525061287037354697016748781112923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (489788204203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-59967609685 : Int) * (-59967609685 : Int) * (239892484976399626865209 : Int) = (3596114211332505799225 : Int) * 489788204203 * 489788204203 := rfl
  have hBridge37 : (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) = N3.frac (3596114211332505799225) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082E2LogY ^ 2) = (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogY) := pow_two q11EdgeS003G007082E2LogY
  have hBridge39 : (q11EdgeS003G007082E2LogY ^ 2) = N3.frac (3596114211332505799225) (239892484976399626865209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 239892484976399626865209 - (3596114211332505799225 : Int) * 1) * (239892484976399626865209 : Int) = (236296370765067121065984 : Int) * 1 * 239892484976399626865209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2)) = N3.frac (236296370765067121065984) (239892484976399626865209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (93348679916235225774722667163889957926117371189199801733142631787897686949498639533927106095770152662426501064046667775525061287037354697016748781112923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239892484976399626865209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (91949334228149465844257129809681389716994475004477766247058277144393184067457709198059561160433596509513321206222063348308632892716643433828398135246848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (236296370765067121065984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125 : Int) * 239892484976399626865209 * (91949334228149465844257129809681389716994475004477766247058277144393184067457709198059561160433596509513321206222063348308632892716643433828398135246848 : Int) = (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125 : Int) * 93348679916235225774722667163889957926117371189199801733142631787897686949498639533927106095770152662426501064046667775525061287037354697016748781112923 * (236296370765067121065984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))) = N3.frac (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125) (91949334228149465844257129809681389716994475004477766247058277144393184067457709198059561160433596509513321206222063348308632892716643433828398135246848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (91949334228149465844257129809681389716994475004477766247058277144393184067457709198059561160433596509513321206222063348308632892716643433828398135246848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125 : Int) * (45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424 : Int) = (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125 : Int) * 1 * 91949334228149465844257129809681389716994475004477766247058277144393184067457709198059561160433596509513321206222063348308632892716643433828398135246848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2)))) = N3.frac (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125) (45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G007082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G007082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G007082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G007082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((859641189037 : Int) * 274877906944 - (214910297259 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G007082E2LogUp - q11EdgeS003G007082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (859641189036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (214910297259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (859641189036 : Int) = (1 : Int) * 1099511627776 * (214910297259 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082E2LogUp - q11EdgeS003G007082E2LogDown) / q11EdgeS003G007082E2LogDown) = N3.frac (1) (859641189036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (216737716394923740918606091694248990047201262510554734725208796126069648159007457395426108449593477486709971414666292178156063247117802379738367033081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-66366285774854255298158649629489115257974061277359088670400303750216602470389609855210407841879643433027230446314780023582141682840 : Int) * 45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424 - (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125 : Int) * 269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271) * (216737716394923740918606091694248990047201262510554734725208796126069648159007457395426108449593477486709971414666292178156063247117802379738367033081856 : Int) = (-53340518605221482776450759363771706894290437396265901068812777477594667690781433480799254839541795215746657055685326397527759624770114437407770991148115 : Int) * 269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 * 45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) = N3.frac (-53340518605221482776450759363771706894290437396265901068812777477594667690781433480799254839541795215746657055685326397527759624770114437407770991148115) (216737716394923740918606091694248990047201262510554734725208796126069648159007457395426108449593477486709971414666292178156063247117802379738367033081856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (216737716394923740918606091694248990047201262510554734725208796126069648159007457395426108449593477486709971414666292178156063247117802379738367033081856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (103348596761190290889075322959064955733872061972882621157268903792414497451308945367539457535549868338923440654118677224233657477911854925030883328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53340518605221482776450759363771706894290437396265901068812777477594667690781433480799254839541795215746657055685326397527759624770114437407770991148115 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 216737716394923740918606091694248990047201262510554734725208796126069648159007457395426108449593477486709971414666292178156063247117802379738367033081856) * (103348596761190290889075322959064955733872061972882621157268903792414497451308945367539457535549868338923440654118677224233657477911854925030883328000000000000000000000 : Int) = (-168706318228486219778360469115981024440008899004819677835679774390515693189493442828772739586860764835303379725846906842918457802714152413956622498110284192839766025583 : Int) * 216737716394923740918606091694248990047201262510554734725208796126069648159007457395426108449593477486709971414666292178156063247117802379738367033081856 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) + ((q11EdgeS003G007082E2LogK : Rat) * L2.hi)) = N3.frac (-168706318228486219778360469115981024440008899004819677835679774390515693189493442828772739586860764835303379725846906842918457802714152413956622498110284192839766025583) (103348596761190290889075322959064955733872061972882621157268903792414497451308945367539457535549868338923440654118677224233657477911854925030883328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-66366285774854255298158649629489115257974061277359088670400303750216602470389609855210407841879643433027230446314780023582141682840 : Int) * 45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424 + (129693316492247016788990679708405419983450172855972181650160179705794608784831966756387070564183930665611586942081000751583451960567626953125 : Int) * 269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271) * (1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992 : Int) = (-373383630227990620546667012438328563399278304054953596073195278354252101974887590185795874070871019852990459965866920044516971323786293232456933559130555 : Int) * 269665117639325837404236353829822720469536823257080775506491430799679838055261197967976731159988279087023350770042552323974106176271 * 45974667114074732922128564904840694858497237502238883123529138572196592033728854599029780580216798254756660603111031674154316446358321716914199067623424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) = N3.frac (-373383630227990620546667012438328563399278304054953596073195278354252101974887590185795874070871019852990459965866920044516971323786293232456933559130555) (1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (859641189036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-373383630227990620546667012438328563399278304054953596073195278354252101974887590185795874070871019852990459965866920044516971323786293232456933559130555 : Int) * 859641189036 + (1 : Int) * 1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992) * (1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992 : Int) = (-373383630226225739996369264331450073995006497679495446861527630154281513737190261375559038892188746762520160838366598475685475432342731201557252711537083 : Int) * 1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992 * 859641189036 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) + ((q11EdgeS003G007082E2LogUp - q11EdgeS003G007082E2LogDown) / q11EdgeS003G007082E2LogDown)) = N3.frac (-373383630226225739996369264331450073995006497679495446861527630154281513737190261375559038892188746762520160838366598475685475432342731201557252711537083) (1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (723440177328332036223527260713454690137104433810178348100882326546901482159162617572776202748849078372464084578830740569635602345382984475216183296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-373383630226225739996369264331450073995006497679495446861527630154281513737190261375559038892188746762520160838366598475685475432342731201557252711537083 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992) * (723440177328332036223527260713454690137104433810178348100882326546901482159162617572776202748849078372464084578830740569635602345382984475216183296000000000000000000000 : Int) = (-1180944227594480366717613755439826991523269533434965053847474070403243275948379121861898488298234778747539839612011934120301306621689669223712149803228130233650097781239 : Int) * 1517164014764466186430242641859742930330408837573883143076461572882487537113052201767982759147154342406969799902664045247092442729824616658168569231572992 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) + ((q11EdgeS003G007082E2LogUp - q11EdgeS003G007082E2LogDown) / q11EdgeS003G007082E2LogDown)) + ((q11EdgeS003G007082E2LogK : Rat) * L2.lo)) = N3.frac (-1180944227594480366717613755439826991523269533434965053847474070403243275948379121861898488298234778747539839612011934120301306621689669223712149803228130233650097781239) (723440177328332036223527260713454690137104433810178348100882326546901482159162617572776202748849078372464084578830740569635602345382984475216183296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (103348596761190290889075322959064955733872061972882621157268903792414497451308945367539457535549868338923440654118677224233657477911854925030883328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1794843513939 : Int) * 103348596761190290889075322959064955733872061972882621157268903792414497451308945367539457535549868338923440654118677224233657477911854925030883328000000000000000000000 ≤ (-168706318228486219778360469115981024440008899004819677835679774390515693189493442828772739586860764835303379725846906842918457802714152413956622498110284192839766025583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20791918707523788096156685972194833353350240633248643515411903861174513036386877815965416069389638774326159242157756951631978246408256972268652156786573268253610606592 rfl
  have hInt115 : (-168706318228486219778360469115981024440008899004819677835679774390515693189493442828772739586860764835303379725846906842918457802714152413956622498110284192839766025583 : Int) * 1099511627776 < ((-1794843513939 : Int)+1) * 103348596761190290889075322959064955733872061972882621157268903792414497451308945367539457535549868338923440654118677224233657477911854925030883328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82556678053666502792918636986870122380521821339633977641856999931239984414922067551574041466160229564597281411960920272601679231503597952762231171213426731746389393407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) + ((q11EdgeS003G007082E2LogK : Rat) * L2.hi))) = N3.frac (-1794843513939) 1099511627776 := root129_rdn_cert (-1794843513939 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (723440177328332036223527260713454690137104433810178348100882326546901482159162617572776202748849078372464084578830740569635602345382984475216183296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1794843513931 : Int)-1) * 723440177328332036223527260713454690137104433810178348100882326546901482159162617572776202748849078372464084578830740569635602345382984475216183296000000000000000000000 < (-1180944227594480366717613755439826991523269533434965053847474070403243275948379121861898488298234778747539839612011934120301306621689669223712149803228130233650097781239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494546753327465256438759127375706346851330783499027034053704797441360607787257739906147766650361467721012696916071603164920936131661264930322107198461778528341155905535 rfl
  have hInt119 : (-1180944227594480366717613755439826991523269533434965053847474070403243275948379121861898488298234778747539839612011934120301306621689669223712149803228130233650097781239 : Int) * 1099511627776 ≤ (-1794843513931 : Int) * 723440177328332036223527260713454690137104433810178348100882326546901482159162617572776202748849078372464084578830740569635602345382984475216183296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228893424000866779784768133337748343285773650311151314047177529105540874371904877666628436098487610651451387662759137404714666213721719544894076097538221471658844094464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) + ((q11EdgeS003G007082E2LogUp - q11EdgeS003G007082E2LogDown) / q11EdgeS003G007082E2LogDown)) + ((q11EdgeS003G007082E2LogK : Rat) * L2.lo))) = N3.frac (-1794843513931) 1099511627776 := root129_rup_cert (-1794843513931 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082E2LogPositive.lo = N3.frac (-1794843513939) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G007082E2LogPositive.hi = N3.frac (-1794843513931) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1794843513939 : Int) * 1099511627776 = (-1794843513939 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) + ((q11EdgeS003G007082E2LogK : Rat) * L2.hi))) = q11EdgeS003G007082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1794843513931 : Int) * 1099511627776 = (-1794843513931 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082E2LogY * q11EdgeS003G007082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E2LogY) * q11EdgeS003G007082E2LogP6) / ((1 : Rat) - (q11EdgeS003G007082E2LogY ^ 2))))) + ((q11EdgeS003G007082E2LogUp - q11EdgeS003G007082E2LogDown) / q11EdgeS003G007082E2LogDown)) + ((q11EdgeS003G007082E2LogK : Rat) * L2.lo))) = q11EdgeS003G007082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082E2LogValue : QI := ⟨((-1794843513939 : Rat) / 1099511627776), ((-1794843513931 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082E2LogValue_exact : logI q11EdgeS003G007082E2LogArgument = q11EdgeS003G007082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082E2LogArgument q11EdgeS003G007082E2LogK q11EdgeS003G007082E2LogPositive q11EdgeS003G007082E2LogValue q11EdgeS003G007082E2LogK_exact q11EdgeS003G007082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E2LogArgument = N3.frac (4981006544905583870620265545831172868517681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (4981006544905583870620265545831172868517681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4981006544905583870620265545831172868517680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082E2LogPositive.lo = N3.frac (-1794843513939) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G007082E2LogPositive.hi = N3.frac (-1794843513931) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G007082E2LogValue.lo = N3.frac (-1794843513939) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G007082E2LogValue.hi = N3.frac (-1794843513931) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1794843513939 : Int) * 1099511627776 = (-1794843513939 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G007082E2LogPositive.lo = q11EdgeS003G007082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1794843513931 : Int) * 1099511627776 = (-1794843513931 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G007082E2LogPositive.hi = q11EdgeS003G007082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082E2AtanMagnitude : Rat := ((1928527703118002738041 : Rat) / 1123293124350000000000)
def q11EdgeS003G007082E2AtanReduced : Rat := ((1123293124350000000000 : Rat) / 1928527703118002738041)
def q11EdgeS003G007082E2AtanRatio : Rat := ((318058545581997261959 : Rat) / 4980348530586005476082)
def q11EdgeS003G007082E2AtanDown : Rat := ((17554447597 : Rat) / 274877906944)
def q11EdgeS003G007082E2AtanUp : Rat := ((70217790389 : Rat) / 1099511627776)
def q11EdgeS003G007082E2AtanIndex : Nat := 2
theorem q11EdgeS003G007082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082E2AtanArgument = q11EdgeS003G007082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082E2AtanArgument = N3.frac (1928527703118002738041) (1123293124350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (0 : Int) * 1123293124350000000000 ≤ (1928527703118002738041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1928527703118002738041 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082E2AtanMagnitude = N3.frac (1928527703118002738041) (1123293124350000000000) := rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1928527703118002738041 : Int) * 1123293124350000000000 = (1928527703118002738041 : Int) * 1123293124350000000000 := rfl
  have hBridge11 : q11EdgeS003G007082E2AtanArgument = q11EdgeS003G007082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082E2AtanMagnitude = q11EdgeS003G007082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G007082E2AtanMagnitude = N3.frac (1928527703118002738041) (1123293124350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (1 : Int) * 1123293124350000000000 < (1928527703118002738041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805234578768002738040 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1123293124350000000000 * (1928527703118002738041 : Int) = (1123293124350000000000 : Int) * 1 * (1928527703118002738041 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082E2AtanMagnitude) = N3.frac (1123293124350000000000) (1928527703118002738041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082E2AtanReduced = N3.frac (1123293124350000000000) (1928527703118002738041) := rfl
  have hInt14 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123293124350000000000 : Int) * 1928527703118002738041 = (1123293124350000000000 : Int) * 1928527703118002738041 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082E2AtanMagnitude) = q11EdgeS003G007082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082E2AtanIndex_exact : atIdx q11EdgeS003G007082E2AtanReduced = q11EdgeS003G007082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G007082E2AtanReduced = N3.frac (1123293124350000000000) (1928527703118002738041) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1928527703118002738041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928527703118002738040 rfl
  have hInt12 : (1 : Int) * 1928527703118002738041 ≤ (1123293124350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7057817291681997261959 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G007082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1928527703118002738041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928527703118002738040 rfl
  have hInt24 : (3 : Int) * 1928527703118002738041 ≤ (1123293124350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3200761885445991785877 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G007082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1928527703118002738041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928527703118002738040 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1123293124350000000000 : Int) * 8 < (5 : Int) * 1928527703118002738041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656293520790013690204 rfl
  have hBridge37 : q11EdgeS003G007082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G007082E2AtanIndex]
theorem q11EdgeS003G007082E2AtanRatio_exact : (q11EdgeS003G007082E2AtanReduced - (q11EdgeS003G007082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082E2AtanReduced * ((q11EdgeS003G007082E2AtanIndex : Rat) / 4)) = q11EdgeS003G007082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G007082E2AtanReduced = N3.frac (1123293124350000000000) (1928527703118002738041) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G007082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G007082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G007082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3857055406236005476082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1123293124350000000000 : Int) * 2 - (1 : Int) * 1928527703118002738041) * (3857055406236005476082 : Int) = (318058545581997261959 : Int) * 1928527703118002738041 * 2 := rfl
  have hBridge16 : (q11EdgeS003G007082E2AtanReduced - ((q11EdgeS003G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (318058545581997261959) (3857055406236005476082) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123293124350000000000 : Int) * (1 : Int) * (1928527703118002738041 : Int) = (561646562175000000000 : Int) * 1928527703118002738041 * 2 := rfl
  have hBridge22 : (q11EdgeS003G007082E2AtanReduced * ((q11EdgeS003G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (561646562175000000000) (1928527703118002738041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1928527703118002738041 + (561646562175000000000 : Int) * 1) * (1928527703118002738041 : Int) = (2490174265293002738041 : Int) * 1 * 1928527703118002738041 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082E2AtanReduced * ((q11EdgeS003G007082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2490174265293002738041) (1928527703118002738041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3857055406236005476082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1928527703118002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4980348530586005476082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2490174265293002738041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (318058545581997261959 : Int) * 1928527703118002738041 * (4980348530586005476082 : Int) = (318058545581997261959 : Int) * 3857055406236005476082 * (2490174265293002738041 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082E2AtanReduced - ((q11EdgeS003G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082E2AtanReduced * ((q11EdgeS003G007082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (318058545581997261959) (4980348530586005476082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082E2AtanRatio = N3.frac (318058545581997261959) (4980348530586005476082) := rfl
  have hInt35 : (4980348530586005476082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4980348530586005476082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (318058545581997261959 : Int) * 4980348530586005476082 = (318058545581997261959 : Int) * 4980348530586005476082 := rfl
  have hBridge38 : ((q11EdgeS003G007082E2AtanReduced - ((q11EdgeS003G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082E2AtanReduced * ((q11EdgeS003G007082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082E2AtanDown_exact : rdn q11EdgeS003G007082E2AtanRatio = q11EdgeS003G007082E2AtanDown := by
  have hBridge1 : q11EdgeS003G007082E2AtanRatio = N3.frac (318058545581997261959) (4980348530586005476082) := rfl
  have hInt2 : 0 < (4980348530586005476082 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70217790388 : Int) * 4980348530586005476082 ≤ (318058545581997261959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1056963451969149073368 rfl
  have hInt4 : (318058545581997261959 : Int) * 1099511627776 < ((70217790388 : Int)+1) * 4980348530586005476082 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3923385078616856402713 rfl
  have hBridge5 : (rdn q11EdgeS003G007082E2AtanRatio) = N3.frac (70217790388) 1099511627776 := root129_rdn_cert (70217790388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70217790388 : Int) * 274877906944 = (17554447597 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082E2AtanRatio) = q11EdgeS003G007082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082E2AtanUp_exact : rup q11EdgeS003G007082E2AtanRatio = q11EdgeS003G007082E2AtanUp := by
  have hBridge1 : q11EdgeS003G007082E2AtanRatio = N3.frac (318058545581997261959) (4980348530586005476082) := rfl
  have hInt2 : 0 < (4980348530586005476082 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70217790389 : Int)-1) * 4980348530586005476082 < (318058545581997261959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056963451969149073367 rfl
  have hInt4 : (318058545581997261959 : Int) * 1099511627776 ≤ (70217790389 : Int) * 4980348530586005476082 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3923385078616856402714 rfl
  have hBridge5 : (rup q11EdgeS003G007082E2AtanRatio) = N3.frac (70217790389) 1099511627776 := root129_rup_cert (70217790389 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082E2AtanUp = N3.frac (70217790389) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70217790389 : Int) * 1099511627776 = (70217790389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082E2AtanRatio) = q11EdgeS003G007082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082E2AtanH0 : Rat := ((8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G007082E2AtanH1 : Rat := ((37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G007082E2AtanH2 : Rat := ((298063800828699537692724487800080944089700472228180695451730564060669853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G007082E2AtanH3 : Rat := ((563403215700333955025375651388347337285481939759 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G007082E2AtanH4 : Rat := ((828363073311135185940815 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G007082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082E2AtanP1 : Rat := ((308158630435819074409 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G007082E2AtanP2 : Rat := ((94961741512079717985429264958717478699281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G007082E2AtanP3 : Rat := ((29263280208162752635237537036616917195874084107480818673799929 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G007082E2AtanP4 : Rat := ((9017732351007044363596388837696978027055241004082900923229510281874317955629916961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G007082E2AtanP5 : Rat := ((2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G007082E2AtanP6 : Rat := ((856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G007082E2AtanH6_exact : hsum (-q11EdgeS003G007082E2AtanDown ^ 2) 6 0 = q11EdgeS003G007082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge8 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (-308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082E2AtanH5_exact : hsum (-q11EdgeS003G007082E2AtanDown ^ 2) 5 1 = q11EdgeS003G007082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge8 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (-308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-308158630435819074409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH6)) = q11EdgeS003G007082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E2AtanDown ^ 2) 5 0 q11EdgeS003G007082E2AtanH6 q11EdgeS003G007082E2AtanH5 q11EdgeS003G007082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3dca9158429c7467 : q11EdgeS003G007082E2AtanH4 = N3.frac (828363073311135185940815) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanH4_exact : hsum (-q11EdgeS003G007082E2AtanDown ^ 2) 4 2 = q11EdgeS003G007082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge8 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (-308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E2AtanH4 = N3.frac (828363073311135185940815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3dca9158429c7467
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-308158630435819074409 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-308158630435819074409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH5) = N3.frac (-308158630435819074409) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-308158630435819074409 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828363073311135185940815 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH5)) = N3.frac (828363073311135185940815) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828363073311135185940815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828363073311135185940815 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH5)) = q11EdgeS003G007082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E2AtanDown ^ 2) 4 1 q11EdgeS003G007082E2AtanH5 q11EdgeS003G007082E2AtanH4 q11EdgeS003G007082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a05142c094527424 : q11EdgeS003G007082E2AtanH3 = N3.frac (563403215700333955025375651388347337285481939759) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanH3_exact : hsum (-q11EdgeS003G007082E2AtanDown ^ 2) 3 3 = q11EdgeS003G007082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge8 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (-308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E2AtanH3 = N3.frac (563403215700333955025375651388347337285481939759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a05142c094527424
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E2AtanH4 = N3.frac (828363073311135185940815) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3dca9158429c7467
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-308158630435819074409 : Int) * (828363073311135185940815 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-255267230175165410529370359093248103155103335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH4) = N3.frac (-255267230175165410529370359093248103155103335) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-255267230175165410529370359093248103155103335 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563403215700333955025375651388347337285481939759 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH4)) = N3.frac (563403215700333955025375651388347337285481939759) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563403215700333955025375651388347337285481939759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563403215700333955025375651388347337285481939759 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH4)) = q11EdgeS003G007082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E2AtanDown ^ 2) 3 2 q11EdgeS003G007082E2AtanH4 q11EdgeS003G007082E2AtanH3 q11EdgeS003G007082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_16f2d342f6d7b71c : q11EdgeS003G007082E2AtanH2 = N3.frac (298063800828699537692724487800080944089700472228180695451730564060669853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanH2_exact : hsum (-q11EdgeS003G007082E2AtanDown ^ 2) 2 4 = q11EdgeS003G007082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge8 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (-308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E2AtanH2 = N3.frac (298063800828699537692724487800080944089700472228180695451730564060669853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_16f2d342f6d7b71c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E2AtanH3 = N3.frac (563403215700333955025375651388347337285481939759) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a05142c094527424
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-308158630435819074409 : Int) * (563403215700333955025375651388347337285481939759 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-173617563333351270108675096958544163917637025789834443749253276527431 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH3) = N3.frac (-173617563333351270108675096958544163917637025789834443749253276527431) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-173617563333351270108675096958544163917637025789834443749253276527431 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298063800828699537692724487800080944089700472228180695451730564060669853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH3)) = N3.frac (298063800828699537692724487800080944089700472228180695451730564060669853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298063800828699537692724487800080944089700472228180695451730564060669853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298063800828699537692724487800080944089700472228180695451730564060669853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH3)) = q11EdgeS003G007082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E2AtanDown ^ 2) 2 3 q11EdgeS003G007082E2AtanH3 q11EdgeS003G007082E2AtanH2 q11EdgeS003G007082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a91a290b5dca1f0 : q11EdgeS003G007082E2AtanH1 = N3.frac (37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanH1_exact : hsum (-q11EdgeS003G007082E2AtanDown ^ 2) 1 5 = q11EdgeS003G007082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge8 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (-308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E2AtanH1 = N3.frac (37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7a91a290b5dca1f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E2AtanH2 = N3.frac (298063800828699537692724487800080944089700472228180695451730564060669853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_16f2d342f6d7b71c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-308158630435819074409 : Int) * (298063800828699537692724487800080944089700472228180695451730564060669853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-91850932645866804009015698808334051346268584320641349379388442287838389348958005854990091877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH2) = N3.frac (-91850932645866804009015698808334051346268584320641349379388442287838389348958005854990091877) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-91850932645866804009015698808334051346268584320641349379388442287838389348958005854990091877 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH2)) = N3.frac (37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH2)) = q11EdgeS003G007082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E2AtanDown ^ 2) 1 4 q11EdgeS003G007082E2AtanH2 q11EdgeS003G007082E2AtanH1 q11EdgeS003G007082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82714e8e7ea03845 : q11EdgeS003G007082E2AtanH0 = N3.frac (8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanH0_exact : hsum (-q11EdgeS003G007082E2AtanDown ^ 2) 0 6 = q11EdgeS003G007082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge8 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (-308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E2AtanH0 = N3.frac (8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_82714e8e7ea03845
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E2AtanH1 = N3.frac (37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7a91a290b5dca1f0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-308158630435819074409 : Int) * (37552573910015436070231860622996974364884867330625860562376487061781128030277504324414193416603 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-11572149745450228061393723354964655929164476291649045745357092926145214574315329469530020657896088369856220793012627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH1) = N3.frac (-11572149745450228061393723354964655929164476291649045745357092926145214574315329469530020657896088369856220793012627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-11572149745450228061393723354964655929164476291649045745357092926145214574315329469530020657896088369856220793012627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH1)) = N3.frac (8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082E2AtanDown ^ 2)) * q11EdgeS003G007082E2AtanH1)) = q11EdgeS003G007082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E2AtanDown ^ 2) 0 5 q11EdgeS003G007082E2AtanH1 q11EdgeS003G007082E2AtanH0 q11EdgeS003G007082E2AtanH1_exact hBridge33
theorem q11EdgeS003G007082E2AtanP0_exact : (q11EdgeS003G007082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G007082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03b11df2b378be87 : q11EdgeS003G007082E2AtanP1 = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanP1_exact : (q11EdgeS003G007082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G007082E2AtanP1 = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_03b11df2b378be87
  have hBridge2 : q11EdgeS003G007082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge10 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (308158630435819074409 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E2AtanP0 * (q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (308158630435819074409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (308158630435819074409 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E2AtanP0 * (q11EdgeS003G007082E2AtanDown ^ 2)) = q11EdgeS003G007082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2AtanDown ^ 2) 0 q11EdgeS003G007082E2AtanP0 q11EdgeS003G007082E2AtanP1 q11EdgeS003G007082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f67190bf4fb5eb5 : q11EdgeS003G007082E2AtanP2 = N3.frac (94961741512079717985429264958717478699281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanP2_exact : (q11EdgeS003G007082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G007082E2AtanP2 = N3.frac (94961741512079717985429264958717478699281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0f67190bf4fb5eb5
  have hBridge2 : q11EdgeS003G007082E2AtanP1 = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_03b11df2b378be87
  have hBridge3 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge10 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (308158630435819074409 : Int) * (308158630435819074409 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (94961741512079717985429264958717478699281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E2AtanP1 * (q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (94961741512079717985429264958717478699281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94961741512079717985429264958717478699281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (94961741512079717985429264958717478699281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E2AtanP1 * (q11EdgeS003G007082E2AtanDown ^ 2)) = q11EdgeS003G007082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2AtanDown ^ 2) 1 q11EdgeS003G007082E2AtanP1 q11EdgeS003G007082E2AtanP2 q11EdgeS003G007082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b6071faec1b226c : q11EdgeS003G007082E2AtanP3 = N3.frac (29263280208162752635237537036616917195874084107480818673799929) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanP3_exact : (q11EdgeS003G007082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G007082E2AtanP3 = N3.frac (29263280208162752635237537036616917195874084107480818673799929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0b6071faec1b226c
  have hBridge2 : q11EdgeS003G007082E2AtanP2 = N3.frac (94961741512079717985429264958717478699281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0f67190bf4fb5eb5
  have hBridge3 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge10 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94961741512079717985429264958717478699281 : Int) * (308158630435819074409 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (29263280208162752635237537036616917195874084107480818673799929 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E2AtanP2 * (q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (29263280208162752635237537036616917195874084107480818673799929) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29263280208162752635237537036616917195874084107480818673799929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (29263280208162752635237537036616917195874084107480818673799929 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E2AtanP2 * (q11EdgeS003G007082E2AtanDown ^ 2)) = q11EdgeS003G007082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2AtanDown ^ 2) 2 q11EdgeS003G007082E2AtanP2 q11EdgeS003G007082E2AtanP3 q11EdgeS003G007082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a802cca36b30b4b : q11EdgeS003G007082E2AtanP4 = N3.frac (9017732351007044363596388837696978027055241004082900923229510281874317955629916961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanP4_exact : (q11EdgeS003G007082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G007082E2AtanP4 = N3.frac (9017732351007044363596388837696978027055241004082900923229510281874317955629916961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1a802cca36b30b4b
  have hBridge2 : q11EdgeS003G007082E2AtanP3 = N3.frac (29263280208162752635237537036616917195874084107480818673799929) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0b6071faec1b226c
  have hBridge3 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge10 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29263280208162752635237537036616917195874084107480818673799929 : Int) * (308158630435819074409 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (9017732351007044363596388837696978027055241004082900923229510281874317955629916961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E2AtanP3 * (q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (9017732351007044363596388837696978027055241004082900923229510281874317955629916961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9017732351007044363596388837696978027055241004082900923229510281874317955629916961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (9017732351007044363596388837696978027055241004082900923229510281874317955629916961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E2AtanP3 * (q11EdgeS003G007082E2AtanDown ^ 2)) = q11EdgeS003G007082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2AtanDown ^ 2) 3 q11EdgeS003G007082E2AtanP3 q11EdgeS003G007082E2AtanP4 q11EdgeS003G007082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_968fdd48ac7d593a : q11EdgeS003G007082E2AtanP5 = N3.frac (2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanP5_exact : (q11EdgeS003G007082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G007082E2AtanP5 = N3.frac (2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_968fdd48ac7d593a
  have hBridge2 : q11EdgeS003G007082E2AtanP4 = N3.frac (9017732351007044363596388837696978027055241004082900923229510281874317955629916961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1a802cca36b30b4b
  have hBridge3 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge10 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9017732351007044363596388837696978027055241004082900923229510281874317955629916961 : Int) * (308158630435819074409 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E2AtanP4 * (q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E2AtanP4 * (q11EdgeS003G007082E2AtanDown ^ 2)) = q11EdgeS003G007082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2AtanDown ^ 2) 4 q11EdgeS003G007082E2AtanP4 q11EdgeS003G007082E2AtanP5 q11EdgeS003G007082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bbe84db042fea3ab : q11EdgeS003G007082E2AtanP6 = N3.frac (856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanP6_exact : (q11EdgeS003G007082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G007082E2AtanP6 = N3.frac (856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bbe84db042fea3ab
  have hBridge2 : q11EdgeS003G007082E2AtanP5 = N3.frac (2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_968fdd48ac7d593a
  have hBridge3 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17554447597 : Int) * (17554447597 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (308158630435819074409 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E2AtanDown ^ 2) = (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanDown) := pow_two q11EdgeS003G007082E2AtanDown
  have hBridge10 : (q11EdgeS003G007082E2AtanDown ^ 2) = N3.frac (308158630435819074409) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2778892050923109677919070630753371741657402293105637249239974734298840391512129938806322970492550151049 : Int) * (308158630435819074409 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E2AtanP5 * (q11EdgeS003G007082E2AtanDown ^ 2)) = N3.frac (856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E2AtanP5 * (q11EdgeS003G007082E2AtanDown ^ 2)) = q11EdgeS003G007082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E2AtanDown ^ 2) 5 q11EdgeS003G007082E2AtanP5 q11EdgeS003G007082E2AtanP6 q11EdgeS003G007082E2AtanP5_exact hBridge19
def q11EdgeS003G007082E2AtanSeries : QI := ⟨((146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843 : Rat) / (45045 * 2 ^ 494)), ((146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G007082E2AtanShifted : QI := ⟨((115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G007082E2AtanPositive : QI := ⟨((45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759 : Rat) / (859165191650390625 * 2 ^ 494)), ((229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G007082E2AtanValue : QI := ⟨((1147200325395 : Rat) / 1099511627776), ((1147200325397 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a08b3efb81885bcb : q11EdgeS003G007082E2AtanSeries.lo = N3.frac (146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d1a6dc3de5d7946 : q11EdgeS003G007082E2AtanSeries.hi = N3.frac (146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanSeries_exact : atser q11EdgeS003G007082E2AtanRatio = q11EdgeS003G007082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082E2AtanRatio q11EdgeS003G007082E2AtanDown q11EdgeS003G007082E2AtanUp q11EdgeS003G007082E2AtanH0 q11EdgeS003G007082E2AtanP6 q11EdgeS003G007082E2AtanSeries
    q11EdgeS003G007082E2AtanDown_exact q11EdgeS003G007082E2AtanUp_exact q11EdgeS003G007082E2AtanH0_exact q11EdgeS003G007082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E2AtanDown = N3.frac (17554447597) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G007082E2AtanUp = N3.frac (70217790389) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082E2AtanH0 = N3.frac (8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_82714e8e7ea03845
  have hBridge7 : q11EdgeS003G007082E2AtanP6 = N3.frac (856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bbe84db042fea3ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (17554447597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17554447597 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17554447597 : Int) * (8521424817161229176347785898332386708733416559468524248282195197430818906565549343564872015165618455092329153357807213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (149588905404632103876304679399251452166400063235962243087393612861424379528101775197127294960236638446014389919295003311437117161 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanH0) = N3.frac (149588905404632103876304679399251452166400063235962243087393612861424379528101775197127294960236638446014389919295003311437117161) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17554447597 : Int) * (856339568541449875203119410304874371294289302807316954967412103380023293061707915355379971751224167070331528530188320405041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (15032568081198471556655349419130458944553922631488710474145044611488165474691125287426129346130204961436107831000101303091738049136477 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanP6) = N3.frac (15032568081198471556655349419130458944553922631488710474145044611488165474691125287426129346130204961436107831000101303091738049136477) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15032568081198471556655349419130458944553922631488710474145044611488165474691125287426129346130204961436107831000101303091738049136477 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (15032568081198471556655349419130458944553922631488710474145044611488165474691125287426129346130204961436107831000101303091738049136477 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanP6) / (13 : Rat)) = N3.frac (15032568081198471556655349419130458944553922631488710474145044611488165474691125287426129346130204961436107831000101303091738049136477) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((149588905404632103876304679399251452166400063235962243087393612861424379528101775197127294960236638446014389919295003311437117161 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (15032568081198471556655349419130458944553922631488710474145044611488165474691125287426129346130204961436107831000101303091738049136477 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanH0) - ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanP6) / (13 : Rat))) = N3.frac (146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((149588905404632103876304679399251452166400063235962243087393612861424379528101775197127294960236638446014389919295003311437117161 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (15032568081198471556655349419130458944553922631488710474145044611488165474691125287426129346130204961436107831000101303091738049136477 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (146934035683134506750551626879122761156005091883014421534142417302538284640291868166310186322656203503996814376563610071397766716843671868111899296000453 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanH0) + ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanP6) / (13 : Rat))) = N3.frac (146934035683134506750551626879122761156005091883014421534142417302538284640291868166310186322656203503996814376563610071397766716843671868111899296000453) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((70217790389 : Int) * 274877906944 - (17554447597 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G007082E2AtanUp - q11EdgeS003G007082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((146934035683134506750551626879122761156005091883014421534142417302538284640291868166310186322656203503996814376563610071397766716843671868111899296000453 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanH0) + ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G007082E2AtanUp - q11EdgeS003G007082E2AtanDown)) = N3.frac (146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082E2AtanSeries.lo = N3.frac (146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a08b3efb81885bcb
  have hBridge52 : q11EdgeS003G007082E2AtanSeries.hi = N3.frac (146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d1a6dc3de5d7946
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanH0) - ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanP6) / (13 : Rat))) = q11EdgeS003G007082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanH0) + ((q11EdgeS003G007082E2AtanDown * q11EdgeS003G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G007082E2AtanUp - q11EdgeS003G007082E2AtanDown)) = q11EdgeS003G007082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8097e4d0ed367f40 : q11EdgeS003G007082E2AtanShifted.lo = N3.frac (115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97b5e3aabccf0625 : q11EdgeS003G007082E2AtanShifted.hi = N3.frac (23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanShifted_exact : atanS q11EdgeS003G007082E2AtanReduced = q11EdgeS003G007082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082E2AtanReduced q11EdgeS003G007082E2AtanRatio q11EdgeS003G007082E2AtanIndex q11EdgeS003G007082E2AtanSeries q11EdgeS003G007082E2AtanShifted
    q11EdgeS003G007082E2AtanIndex_exact q11EdgeS003G007082E2AtanRatio_exact q11EdgeS003G007082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G007082E2AtanSeries.lo = N3.frac (146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a08b3efb81885bcb
  have hBridge9 : q11EdgeS003G007082E2AtanSeries.hi = N3.frac (146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d1a6dc3de5d7946
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (146934035683134402574854824173714873534433617308933935775458581085774698815132710553323446713157961640920445694243227319170497886141641442367218780214843 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G007082E2AtanSeries.lo) = N3.frac (115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (146934035685229895572048946071749595775289262395011847140040672792162587105705749557226538927854813160278509084447421129686039355884700100454999915489733 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G007082E2AtanSeries.hi) = N3.frac (23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G007082E2AtanShifted.lo = N3.frac (115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8097e4d0ed367f40
  have hBridge21 : q11EdgeS003G007082E2AtanShifted.hi = N3.frac (23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_97b5e3aabccf0625
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G007082E2AtanSeries.lo) = q11EdgeS003G007082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G007082E2AtanSeries.hi) = q11EdgeS003G007082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G007082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cdf262c4b44b4627 : q11EdgeS003G007082E2AtanPositive.lo = N3.frac (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e77a6e8a5a47e2b6 : q11EdgeS003G007082E2AtanPositive.hi = N3.frac (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E2AtanPositive_exact : atanP q11EdgeS003G007082E2AtanMagnitude = q11EdgeS003G007082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082E2AtanMagnitude q11EdgeS003G007082E2AtanReduced q11EdgeS003G007082E2AtanShifted q11EdgeS003G007082E2AtanPositive
    q11EdgeS003G007082E2AtanReduced_exact q11EdgeS003G007082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E2AtanMagnitude = N3.frac (1928527703118002738041) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (1 : Int) * 1123293124350000000000 < (1928527703118002738041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805234578768002738040 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082E2AtanShifted.lo = N3.frac (115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8097e4d0ed367f40
  have hBridge24 : q11EdgeS003G007082E2AtanShifted.hi = N3.frac (23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_97b5e3aabccf0625
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (23176837731033125848528414260101515932426811959384978201230410588537177793090128944072977230872802807053981971380381440919512120733660673752080429441623458958198130929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082E2AtanShifted.hi) = N3.frac (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (115884188654965787457259035042574642615323812173894667262318671244892830355430142278354113555680705877105240345759699885111633461837856503326607613033462859379765121867 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082E2AtanShifted.lo) = N3.frac (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082E2AtanPositive.lo = N3.frac (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cdf262c4b44b4627
  have hBridge46 : q11EdgeS003G007082E2AtanPositive.hi = N3.frac (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e77a6e8a5a47e2b6
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082E2AtanShifted.hi) = q11EdgeS003G007082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082E2AtanShifted.lo) = q11EdgeS003G007082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082E2AtanValue_exact : atanI q11EdgeS003G007082E2AtanArgument = q11EdgeS003G007082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082E2AtanArgument q11EdgeS003G007082E2AtanMagnitude q11EdgeS003G007082E2AtanPositive q11EdgeS003G007082E2AtanValue
    q11EdgeS003G007082E2AtanMagnitude_exact q11EdgeS003G007082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E2AtanArgument = N3.frac (1928527703118002738041) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (0 : Int) * 1123293124350000000000 ≤ (1928527703118002738041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1928527703118002738041 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082E2AtanPositive.lo = N3.frac (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cdf262c4b44b4627
  have hBridge10 : q11EdgeS003G007082E2AtanPositive.hi = N3.frac (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e77a6e8a5a47e2b6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1147200325395 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18726475147855003486661840283256893354837815453594749618733255309571652094376634444396525109146836744035270217158968017955003333739444715577609130175428900630491561984 rfl
  have hInt13 : (45849432713540327011507984591368830688041783110058982459131184346738785615215222946874263204309909722505978471394668646086070973206752608782708930064193668697203455759 : Int) * 1099511627776 < ((1147200325395 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25217013429952455907895674471753474220926435589012633347032596329904869772853472542578221269757849456244231067954707397146701061408536788054216175424571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS003G007082E2AtanPositive.lo) = N3.frac (1147200325395) 1099511627776 := root129_rdn_cert (1147200325395 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1147200325397 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93643300802311376486121605724726213579328633907279252709178116847005926349273985262096488095547847089681713326454868356820876224960259992963144570646193429902197260287 rfl
  have hInt17 : (229247163567901476844021546429222276971883101042200395228883409707552171260240763467369001666913609445368930527588167704923269539992051794724881794374322316488038444213 : Int) * 1099511627776 ≤ (1147200325397 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 126074142086725920486665968050325624299492621305757662119651141350376682986876549672777243798975583911715793099113508718687645750779647525195981957353806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS003G007082E2AtanPositive.hi) = N3.frac (1147200325397) 1099511627776 := root129_rup_cert (1147200325397 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082E2AtanValue.lo = N3.frac (1147200325395) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G007082E2AtanValue.hi = N3.frac (1147200325397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1147200325395 : Int) * 1099511627776 = (1147200325395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082E2AtanPositive.lo) = q11EdgeS003G007082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1147200325397 : Int) * 1099511627776 = (1147200325397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082E2AtanPositive.hi) = q11EdgeS003G007082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082E2 : EV := ⟨⟨((-507614322329 : Rat) / 1099511627776), ((-253807161163 : Rat) / 549755813888)⟩, ⟨((-1794843513939 : Rat) / 2199023255552), ((-1794843513931 : Rat) / 2199023255552)⟩, ⟨((1147200325395 : Rat) / 1099511627776), ((1147200325397 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G007082E2AtU_exact : edge q11EdgeS003G007082E2U q11EdgeS003G007082Y = q11EdgeS003G007082E2 := by
  refine q11Edge082_exact q11EdgeS003G007082E2U q11EdgeS003G007082Y q11EdgeS003G007082E2LogArgument q11EdgeS003G007082E2AtanArgument q11EdgeS003G007082E2LogValue q11EdgeS003G007082E2AtanValue q11EdgeS003G007082E2
    q11EdgeS003G007082E2LogArgument_exact q11EdgeS003G007082E2AtanArgument_exact q11EdgeS003G007082E2LogValue_exact q11EdgeS003G007082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E2U = N3.frac (1928527703118002738041) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (1928527703118002738041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1928527703118002738041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082E2LogValue.lo = N3.frac (-1794843513939) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G007082E2LogValue.hi = N3.frac (-1794843513931) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1794843513939 : Int) * (2199023255552 : Int) = (-1794843513939 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.lo) = N3.frac (-1794843513939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1794843513931 : Int) * (2199023255552 : Int) = (-1794843513931 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.hi) = N3.frac (-1794843513931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082E2AtanValue.lo = N3.frac (1147200325395) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G007082E2AtanValue.hi = N3.frac (1147200325397) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1794843513939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3993866769491 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3993866769491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1928527703118002738041 : Int) * (-3993866769491 : Int) * (11100938055803387907065868451840000 : Int) = (-7702282707525795923343901403907131 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7702282707525795923343901403907131) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (1147200325395 : Int) * (8672607856096396802395209728 : Int) = (2013503496512947184169140625 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082E2AtanValue.lo) = N3.frac (2013503496512947184169140625) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (382790967441496134726409256960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7702282707525795923343901403907131 : Int) * 8672607856096396802395209728 + (2013503496512947184169140625 : Int) * 11100938055803387907065868451840000) * (382790967441496134726409256960000 : Int) = (-176724076965145638883013841514039 : Int) * 11100938055803387907065868451840000 * 8672607856096396802395209728 := rfl
  have hBridge57 : ((q11EdgeS003G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E2AtanValue.lo)) = N3.frac (-176724076965145638883013841514039) (382790967441496134726409256960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1794843513931 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3993866769483 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3993866769483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1928527703118002738041 : Int) * (-3993866769483 : Int) * (11100938055803387907065868451840000 : Int) = (-7702282707510367701718957382002803 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.hi) - (1 : Rat))) = N3.frac (-7702282707510367701718957382002803) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (1147200325397 : Int) * (8672607856096396802395209728 : Int) = (2013503496516457475182734375 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082E2AtanValue.hi) = N3.frac (2013503496516457475182734375) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7702282707510367701718957382002803 : Int) * 8672607856096396802395209728 + (2013503496516457475182734375 : Int) * 11100938055803387907065868451840000) * (11100938055803387907065868451840000 : Int) = (-5124998231969302133485057382002803 : Int) * 11100938055803387907065868451840000 * 8672607856096396802395209728 := rfl
  have hBridge77 : ((q11EdgeS003G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E2AtanValue.hi)) = N3.frac (-5124998231969302133485057382002803) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (382790967441496134726409256960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-507614322329 : Int) * 382790967441496134726409256960000 ≤ (-176724076965145638883013841514039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318975957849091471422921413492736 rfl
  have hInt80 : (-176724076965145638883013841514039 : Int) * 1099511627776 < ((-507614322329 : Int)+1) * 382790967441496134726409256960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63815009592404663303487843467263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E2AtanValue.lo))) = N3.frac (-507614322329) 1099511627776 := root129_rdn_cert (-507614322329 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11100938055803387907065868451840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-507614322326 : Int)-1) * 11100938055803387907065868451840000 < (-5124998231969302133485057382002803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8952231145042591273823262707023871 rfl
  have hInt84 : (-5124998231969302133485057382002803 : Int) * 1099511627776 ≤ (-507614322326 : Int) * 11100938055803387907065868451840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2148706910760796633242605744816128 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E2AtanValue.hi))) = N3.frac (-507614322326) 1099511627776 := root129_rup_cert (-507614322326 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082E2.g.lo = N3.frac (-507614322329) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-507614322329 : Int) * 1099511627776 = (-507614322329 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E2AtanValue.lo))) = q11EdgeS003G007082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082E2.g.hi = N3.frac (-253807161163) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-507614322326 : Int) * 549755813888 = (-253807161163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E2AtanValue.hi))) = q11EdgeS003G007082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082E2.l.lo = N3.frac (-1794843513939) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1794843513939 : Int) * 2199023255552 = (-1794843513939 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.lo) = q11EdgeS003G007082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082E2.l.hi = N3.frac (-1794843513931) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1794843513931 : Int) * 2199023255552 = (-1794843513931 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E2LogValue.hi) = q11EdgeS003G007082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082E2.a.lo = N3.frac (1147200325395) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1147200325395 : Int) * 1099511627776 = (1147200325395 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G007082E2AtanValue.lo = q11EdgeS003G007082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082E2.a.hi = N3.frac (1147200325397) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1147200325397 : Int) * 1099511627776 = (1147200325397 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G007082E2AtanValue.hi = q11EdgeS003G007082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082E2_exact : edge (q11EdgeS003G007082X - 2) q11EdgeS003G007082Y = q11EdgeS003G007082E2 := by
  rw [q11EdgeS003G007082E2U_exact]
  exact q11EdgeS003G007082E2AtU_exact

end Li2Lean.P0.Q11Data
end
