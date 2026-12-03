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
def q11EdgeS003G007082E0U : Rat := ((12024772049580654828041 : Rat) / 5048122173231326045000)
def q11EdgeS003G007082E0LogArgument : Rat := ((145856930287588126856948296481345323279897681 : Rat) / 25483537475869766202967303309095342025000000)
def q11EdgeS003G007082E0AtanArgument : Rat := ((12024772049580654828041 : Rat) / 1123293124350000000000)
theorem q11EdgeS003G007082E0U_exact : q11EdgeS003G007082X = q11EdgeS003G007082E0U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082E0U = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024772049580654828041 : Int) * 5048122173231326045000 = (12024772049580654828041 : Int) * 5048122173231326045000 := rfl
  have hBridge6 : q11EdgeS003G007082X = q11EdgeS003G007082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G007082E0LogArgument_exact : q11EdgeS003G007082E0U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082E0LogArgument := by
  have hBridge1 : q11EdgeS003G007082E0U = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hInt2 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024772049580654828041 : Int) * (12024772049580654828041 : Int) * (25483537475869766202967303309095342025000000 : Int) = (144595142844376142294025796481345323279897681 : Int) * 5048122173231326045000 * 5048122173231326045000 := rfl
  have hBridge6 : (q11EdgeS003G007082E0U * q11EdgeS003G007082E0U) = N3.frac (144595142844376142294025796481345323279897681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0U ^ 2) = (q11EdgeS003G007082E0U * q11EdgeS003G007082E0U) := pow_two q11EdgeS003G007082E0U
  have hBridge8 : (q11EdgeS003G007082E0U ^ 2) = N3.frac (144595142844376142294025796481345323279897681) (25483537475869766202967303309095342025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144595142844376142294025796481345323279897681 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 25483537475869766202967303309095342025000000) * (25483537475869766202967303309095342025000000 : Int) = (145856930287588126856948296481345323279897681 : Int) * 25483537475869766202967303309095342025000000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082E0U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (145856930287588126856948296481345323279897681) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082E0LogArgument = N3.frac (145856930287588126856948296481345323279897681) (25483537475869766202967303309095342025000000) := rfl
  have hInt23 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145856930287588126856948296481345323279897681 : Int) * 25483537475869766202967303309095342025000000 = (145856930287588126856948296481345323279897681 : Int) * 25483537475869766202967303309095342025000000 := rfl
  have hBridge26 : ((q11EdgeS003G007082E0U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082E0AtanArgument_exact : q11EdgeS003G007082E0U / q11EdgeS003G007082Y = q11EdgeS003G007082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G007082E0U = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024772049580654828041 : Int) * 1009624434646265209 * (1123293124350000000000 : Int) = (12024772049580654828041 : Int) * 5048122173231326045000 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082E0U / q11EdgeS003G007082Y) = N3.frac (12024772049580654828041) (1123293124350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082E0AtanArgument = N3.frac (12024772049580654828041) (1123293124350000000000) := rfl
  have hInt10 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12024772049580654828041 : Int) * 1123293124350000000000 = (12024772049580654828041 : Int) * 1123293124350000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082E0U / q11EdgeS003G007082Y) = q11EdgeS003G007082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082E0LogK : Int := 3
def q11EdgeS003G007082E0LogDown : Rat := ((786642116477 : Rat) / 1099511627776)
def q11EdgeS003G007082E0LogUp : Rat := ((393321058239 : Rat) / 549755813888)
def q11EdgeS003G007082E0LogY : Rat := ((-312869511299 : Rat) / 1886153744253)
theorem q11EdgeS003G007082E0LogK_exact : logRed q11EdgeS003G007082E0LogArgument = q11EdgeS003G007082E0LogK := by
  have hBridge1 : q11EdgeS003G007082E0LogArgument = N3.frac (145856930287588126856948296481345323279897681) (25483537475869766202967303309095342025000000) := rfl
  have hInt2 : (25483537475869766202967303309095342025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11145397809727972678595982570771847348612721 : Int) * 145856930287588126856948296481345323279897681 + (-63791516892041951635302653737864679219701927 : Int) * 25483537475869766202967303309095342025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082E0LogArgument.num = (145856930287588126856948296481345323279897681 : Int) ∧ q11EdgeS003G007082E0LogArgument.den = (25483537475869766202967303309095342025000000 : Nat) := N3.canonical hInt2 (11145397809727972678595982570771847348612721) (-63791516892041951635302653737864679219701927) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145856930287588126856948296481345323279897681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145856930287588126856948296481345323279897681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145856930287588126856948296481345323279897681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25483537475869766202967303309095342025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25483537475869766202967303309095342025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25483537475869766202967303309095342025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101934149903479064811869213236381368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145856930287588126856948296481345323279897681 : Int) * 1 * (101934149903479064811869213236381368100000000 : Int) = (145856930287588126856948296481345323279897681 : Int) * 25483537475869766202967303309095342025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082E0LogArgument / pow2z (2 : Int)) = N3.frac (145856930287588126856948296481345323279897681) (101934149903479064811869213236381368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101934149903479064811869213236381368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101934149903479064811869213236381368099999999 rfl
  have hInt41 : (4 : Int) * 101934149903479064811869213236381368100000000 < (145856930287588126856948296481345323279897681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29834191248848121323368036498510497439693042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G007082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G007082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145856930287588126856948296481345323279897681 : Int) - (Nat.log2 25483537475869766202967303309095342025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G007082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G007082E0LogDown_exact : rdn (q11EdgeS003G007082E0LogArgument / pow2z q11EdgeS003G007082E0LogK) = q11EdgeS003G007082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G007082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogArgument = N3.frac (145856930287588126856948296481345323279897681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203868299806958129623738426472762736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145856930287588126856948296481345323279897681 : Int) * 1 * (203868299806958129623738426472762736200000000 : Int) = (145856930287588126856948296481345323279897681 : Int) * 25483537475869766202967303309095342025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E0LogArgument / pow2z q11EdgeS003G007082E0LogK) = N3.frac (145856930287588126856948296481345323279897681) (203868299806958129623738426472762736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203868299806958129623738426472762736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (786642116477 : Int) * 203868299806958129623738426472762736200000000 ≤ (145856930287588126856948296481345323279897681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203463550995096698506525020019622127637587456 rfl
  have hInt18 : (145856930287588126856948296481345323279897681 : Int) * 1099511627776 < ((786642116477 : Int)+1) * 203868299806958129623738426472762736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404748811861431117213406453140608562412543 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082E0LogArgument / pow2z q11EdgeS003G007082E0LogK)) = N3.frac (786642116477) 1099511627776 := root129_rdn_cert (786642116477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082E0LogDown = N3.frac (786642116477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786642116477 : Int) * 1099511627776 = (786642116477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082E0LogArgument / pow2z q11EdgeS003G007082E0LogK)) = q11EdgeS003G007082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082E0LogUp_exact : rup (q11EdgeS003G007082E0LogArgument / pow2z q11EdgeS003G007082E0LogK) = q11EdgeS003G007082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G007082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogArgument = N3.frac (145856930287588126856948296481345323279897681) (25483537475869766202967303309095342025000000) := rfl
  have hInt10 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203868299806958129623738426472762736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145856930287588126856948296481345323279897681 : Int) * 1 * (203868299806958129623738426472762736200000000 : Int) = (145856930287588126856948296481345323279897681 : Int) * 25483537475869766202967303309095342025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E0LogArgument / pow2z q11EdgeS003G007082E0LogK) = N3.frac (145856930287588126856948296481345323279897681) (203868299806958129623738426472762736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203868299806958129623738426472762736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((786642116478 : Int)-1) * 203868299806958129623738426472762736200000000 < (145856930287588126856948296481345323279897681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203463550995096698506525020019622127637587455 rfl
  have hInt18 : (145856930287588126856948296481345323279897681 : Int) * 1099511627776 ≤ (786642116478 : Int) * 203868299806958129623738426472762736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404748811861431117213406453140608562412544 rfl
  have hBridge19 : (rup (q11EdgeS003G007082E0LogArgument / pow2z q11EdgeS003G007082E0LogK)) = N3.frac (786642116478) 1099511627776 := root129_rup_cert (786642116478 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082E0LogUp = N3.frac (393321058239) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786642116478 : Int) * 549755813888 = (393321058239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082E0LogArgument / pow2z q11EdgeS003G007082E0LogK)) = q11EdgeS003G007082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082E0LogY_exact : logCoordinate q11EdgeS003G007082E0LogDown = q11EdgeS003G007082E0LogY := by
  have hBridge1 : q11EdgeS003G007082E0LogDown = N3.frac (786642116477) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((786642116477 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-312869511299 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082E0LogDown - (1 : Rat)) = N3.frac (-312869511299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((786642116477 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1886153744253 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082E0LogDown + (1 : Rat)) = N3.frac (1886153744253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-312869511299 : Int) * 1099511627776 * (1886153744253 : Int) = (-312869511299 : Int) * 1099511627776 * (1886153744253 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082E0LogDown - (1 : Rat)) / (q11EdgeS003G007082E0LogDown + (1 : Rat))) = N3.frac (-312869511299) (1886153744253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082E0LogDown = ((q11EdgeS003G007082E0LogDown - (1 : Rat)) / (q11EdgeS003G007082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082E0LogDown = N3.frac (-312869511299) (1886153744253) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt23 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-312869511299 : Int) * 1886153744253 = (-312869511299 : Int) * 1886153744253 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082E0LogDown = q11EdgeS003G007082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082E0LogH0 : Rat := ((24604846532456233808961945169082434049028838740117578768531712306086274145396560823530843647539028704919434121985899417434252 : Rat) / 24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985)
def q11EdgeS003G007082E0LogH1 : Rat := ((2322558141020423605562965878870796832359414876598502216299451192368812731287033938573298540524832467 : Rat) / 6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665)
def q11EdgeS003G007082E0LogH2 : Rat := ((392958415239513517997648215377648114391458137067909094298242158462969750112 : Rat) / 1926108556421285887352095208277604695155475865468682281928351157456358591185)
def q11EdgeS003G007082E0LogH3 : Rat := ((15807365198904255398361416541091489481718139931375 : Rat) / 108282076623965477488912532953177645311970053312693)
def q11EdgeS003G007082E0LogH4 : Rat := ((494003967857530869553268 : Rat) / 4348148379617302737312011)
def q11EdgeS003G007082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082E0LogP1 : Rat := ((97887331100475088667401 : Rat) / 3557575946959611330528009)
def q11EdgeS003G007082E0LogP2 : Rat := ((9581929589974037533375704636184092858000094801 : Rat) / 12656346618385575290911854501020763737762733504081)
def q11EdgeS003G007082E0LogP3 : Rat := ((937949514355228118593405876239876358720874641818496917660938758282201 : Rat) / 45025914305952137626412615258437512354283851400566598798325091992486304729)
def q11EdgeS003G007082E0LogP4 : Rat := ((91813374667220027045647227730778305737461354133162818461908472656717037940374062524987229601 : Rat) / 160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561)
def q11EdgeS003G007082E0LogP5 : Rat := ((8987366205502138597788463289166173394840074683952633368289888667767786708634368859922151238285268727275681910937001 : Rat) / 569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049)
def q11EdgeS003G007082E0LogP6 : Rat := ((879749291479208278513825826687283185770462988775400350529810945630268804719704142439449440648514202627708406526101511148251720972353404401 : Rat) / 2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441)
theorem q11EdgeS003G007082E0LogH6_exact : hsum (q11EdgeS003G007082E0LogY ^ 2) 6 0 = q11EdgeS003G007082E0LogH6 := by
  have hBridge1 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt2 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge6 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge8 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082E0LogH5_exact : hsum (q11EdgeS003G007082E0LogY ^ 2) 5 1 = q11EdgeS003G007082E0LogH5 := by
  have hBridge1 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt2 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge6 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge8 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97887331100475088667401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3557575946959611330528009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH6)) = q11EdgeS003G007082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 5 0 q11EdgeS003G007082E0LogH6 q11EdgeS003G007082E0LogH5 q11EdgeS003G007082E0LogH6_exact hBridge32
theorem q11EdgeS003G007082E0LogH4_exact : hsum (q11EdgeS003G007082E0LogY ^ 2) 4 2 = q11EdgeS003G007082E0LogH4 := by
  have hBridge1 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt2 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge6 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge8 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogH4 = N3.frac (494003967857530869553268) (4348148379617302737312011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39133335416555724635808099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97887331100475088667401 : Int) * (1 : Int) * (39133335416555724635808099 : Int) = (97887331100475088667401 : Int) * 3557575946959611330528009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH5) = N3.frac (97887331100475088667401) (39133335416555724635808099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39133335416555724635808099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4348148379617302737312011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39133335416555724635808099 + (97887331100475088667401 : Int) * 9) * (4348148379617302737312011 : Int) = (494003967857530869553268 : Int) * 9 * 39133335416555724635808099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH5)) = N3.frac (494003967857530869553268) (4348148379617302737312011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4348148379617302737312011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4348148379617302737312011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (494003967857530869553268 : Int) * 4348148379617302737312011 = (494003967857530869553268 : Int) * 4348148379617302737312011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH5)) = q11EdgeS003G007082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 4 1 q11EdgeS003G007082E0LogH5 q11EdgeS003G007082E0LogH4 q11EdgeS003G007082E0LogH5_exact hBridge32
theorem q11EdgeS003G007082E0LogH3_exact : hsum (q11EdgeS003G007082E0LogY ^ 2) 3 3 = q11EdgeS003G007082E0LogH3 := by
  have hBridge1 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt2 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge6 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge8 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogH3 = N3.frac (15807365198904255398361416541091489481718139931375) (108282076623965477488912532953177645311970053312693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E0LogH4 = N3.frac (494003967857530869553268) (4348148379617302737312011) := rfl
  have hInt19 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4348148379617302737312011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15468868089137925355558933279025377901710007616099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97887331100475088667401 : Int) * (494003967857530869553268 : Int) * (15468868089137925355558933279025377901710007616099 : Int) = (48356729966618577543211894580873082858304616468 : Int) * 3557575946959611330528009 * 4348148379617302737312011 := rfl
  have hBridge23 : ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH4) = N3.frac (48356729966618577543211894580873082858304616468) (15468868089137925355558933279025377901710007616099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15468868089137925355558933279025377901710007616099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108282076623965477488912532953177645311970053312693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15468868089137925355558933279025377901710007616099 + (48356729966618577543211894580873082858304616468 : Int) * 7) * (108282076623965477488912532953177645311970053312693 : Int) = (15807365198904255398361416541091489481718139931375 : Int) * 7 * 15468868089137925355558933279025377901710007616099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH4)) = N3.frac (15807365198904255398361416541091489481718139931375) (108282076623965477488912532953177645311970053312693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108282076623965477488912532953177645311970053312693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108282076623965477488912532953177645311970053312693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15807365198904255398361416541091489481718139931375 : Int) * 108282076623965477488912532953177645311970053312693 = (15807365198904255398361416541091489481718139931375 : Int) * 108282076623965477488912532953177645311970053312693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH4)) = q11EdgeS003G007082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 3 2 q11EdgeS003G007082E0LogH4 q11EdgeS003G007082E0LogH3 q11EdgeS003G007082E0LogH4_exact hBridge32
theorem q11EdgeS003G007082E0LogH2_exact : hsum (q11EdgeS003G007082E0LogY ^ 2) 2 4 = q11EdgeS003G007082E0LogH2 := by
  have hBridge1 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt2 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge6 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge8 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogH2 = N3.frac (392958415239513517997648215377648114391458137067909094298242158462969750112) (1926108556421285887352095208277604695155475865468682281928351157456358591185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E0LogH3 = N3.frac (15807365198904255398361416541091489481718139931375) (108282076623965477488912532953177645311970053312693) := rfl
  have hInt19 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108282076623965477488912532953177645311970053312693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385221711284257177470419041655520939031095173093736456385670231491271718237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97887331100475088667401 : Int) * (15807365198904255398361416541091489481718139931375 : Int) * (385221711284257177470419041655520939031095173093736456385670231491271718237 : Int) = (1547340791051268105445834744425435072072592794834527582514385394339606375 : Int) * 3557575946959611330528009 * 108282076623965477488912532953177645311970053312693 := rfl
  have hBridge23 : ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH3) = N3.frac (1547340791051268105445834744425435072072592794834527582514385394339606375) (385221711284257177470419041655520939031095173093736456385670231491271718237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385221711284257177470419041655520939031095173093736456385670231491271718237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1926108556421285887352095208277604695155475865468682281928351157456358591185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 385221711284257177470419041655520939031095173093736456385670231491271718237 + (1547340791051268105445834744425435072072592794834527582514385394339606375 : Int) * 5) * (1926108556421285887352095208277604695155475865468682281928351157456358591185 : Int) = (392958415239513517997648215377648114391458137067909094298242158462969750112 : Int) * 5 * 385221711284257177470419041655520939031095173093736456385670231491271718237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH3)) = N3.frac (392958415239513517997648215377648114391458137067909094298242158462969750112) (1926108556421285887352095208277604695155475865468682281928351157456358591185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1926108556421285887352095208277604695155475865468682281928351157456358591185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1926108556421285887352095208277604695155475865468682281928351157456358591185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392958415239513517997648215377648114391458137067909094298242158462969750112 : Int) * 1926108556421285887352095208277604695155475865468682281928351157456358591185 = (392958415239513517997648215377648114391458137067909094298242158462969750112 : Int) * 1926108556421285887352095208277604695155475865468682281928351157456358591185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH3)) = q11EdgeS003G007082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 2 3 q11EdgeS003G007082E0LogH3 q11EdgeS003G007082E0LogH2 q11EdgeS003G007082E0LogH3_exact hBridge32
theorem q11EdgeS003G007082E0LogH1_exact : hsum (q11EdgeS003G007082E0LogY ^ 2) 1 5 = q11EdgeS003G007082E0LogH1 := by
  have hBridge1 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt2 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge6 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge8 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogH1 = N3.frac (2322558141020423605562965878870796832359414876598502216299451192368812731287033938573298540524832467) (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E0LogH2 = N3.frac (392958415239513517997648215377648114391458137067909094298242158462969750112) (1926108556421285887352095208277604695155475865468682281928351157456358591185) := rfl
  have hInt19 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1926108556421285887352095208277604695155475865468682281928351157456358591185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97887331100475088667401 : Int) * (392958415239513517997648215377648114391458137067909094298242158462969750112 : Int) * (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 : Int) = (38465650501268235629001749167500980633223090353583338954670023246494947732818576256185684050498912 : Int) * 3557575946959611330528009 * 1926108556421285887352095208277604695155475865468682281928351157456358591185 := rfl
  have hBridge23 : ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH2) = N3.frac (38465650501268235629001749167500980633223090353583338954670023246494947732818576256185684050498912) (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 + (38465650501268235629001749167500980633223090353583338954670023246494947732818576256185684050498912 : Int) * 3) * (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 : Int) = (2322558141020423605562965878870796832359414876598502216299451192368812731287033938573298540524832467 : Int) * 3 * 6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH2)) = N3.frac (2322558141020423605562965878870796832359414876598502216299451192368812731287033938573298540524832467) (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2322558141020423605562965878870796832359414876598502216299451192368812731287033938573298540524832467 : Int) * 6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 = (2322558141020423605562965878870796832359414876598502216299451192368812731287033938573298540524832467 : Int) * 6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH2)) = q11EdgeS003G007082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 1 4 q11EdgeS003G007082E0LogH2 q11EdgeS003G007082E0LogH1 q11EdgeS003G007082E0LogH2_exact hBridge32
theorem q11EdgeS003G007082E0LogH0_exact : hsum (q11EdgeS003G007082E0LogY ^ 2) 0 6 = q11EdgeS003G007082E0LogH0 := by
  have hBridge1 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt2 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge6 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge8 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082E0LogH0 = N3.frac (24604846532456233808961945169082434049028838740117578768531712306086274145396560823530843647539028704919434121985899417434252) (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082E0LogH1 = N3.frac (2322558141020423605562965878870796832359414876598502216299451192368812731287033938573298540524832467) (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665) := rfl
  have hInt19 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97887331100475088667401 : Int) * (2322558141020423605562965878870796832359414876598502216299451192368812731287033938573298540524832467 : Int) * (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 : Int) = (227349017750170118392176579768119616759787197877603874619387472893350016469939360023081215909007692364037704551895809308267 : Int) * 3557575946959611330528009 * 6852277471557466109801892389109887555178575358734756632034343507366953350662646086951338569423000665 := rfl
  have hBridge23 : ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH1) = N3.frac (227349017750170118392176579768119616759787197877603874619387472893350016469939360023081215909007692364037704551895809308267) (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 + (227349017750170118392176579768119616759787197877603874619387472893350016469939360023081215909007692364037704551895809308267 : Int) * 1) * (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 : Int) = (24604846532456233808961945169082434049028838740117578768531712306086274145396560823530843647539028704919434121985899417434252 : Int) * 1 * 24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH1)) = N3.frac (24604846532456233808961945169082434049028838740117578768531712306086274145396560823530843647539028704919434121985899417434252) (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24604846532456233808961945169082434049028838740117578768531712306086274145396560823530843647539028704919434121985899417434252 : Int) * 24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 = (24604846532456233808961945169082434049028838740117578768531712306086274145396560823530843647539028704919434121985899417434252 : Int) * 24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082E0LogY ^ 2) * q11EdgeS003G007082E0LogH1)) = q11EdgeS003G007082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 0 5 q11EdgeS003G007082E0LogH1 q11EdgeS003G007082E0LogH0 q11EdgeS003G007082E0LogH1_exact hBridge32
theorem q11EdgeS003G007082E0LogP0_exact : (q11EdgeS003G007082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082E0LogP0 := by
  have hBridge1 : q11EdgeS003G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082E0LogP1_exact : (q11EdgeS003G007082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082E0LogP1 := by
  have hBridge1 : q11EdgeS003G007082E0LogP1 = N3.frac (97887331100475088667401) (3557575946959611330528009) := rfl
  have hBridge2 : q11EdgeS003G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt4 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge8 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge10 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97887331100475088667401 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1 * 3557575946959611330528009 := rfl
  have hBridge15 : (q11EdgeS003G007082E0LogP0 * (q11EdgeS003G007082E0LogY ^ 2)) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97887331100475088667401 : Int) * 3557575946959611330528009 = (97887331100475088667401 : Int) * 3557575946959611330528009 := rfl
  have hBridge19 : (q11EdgeS003G007082E0LogP0 * (q11EdgeS003G007082E0LogY ^ 2)) = q11EdgeS003G007082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 0 q11EdgeS003G007082E0LogP0 q11EdgeS003G007082E0LogP1 q11EdgeS003G007082E0LogP0_exact hBridge19
theorem q11EdgeS003G007082E0LogP2_exact : (q11EdgeS003G007082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082E0LogP2 := by
  have hBridge1 : q11EdgeS003G007082E0LogP2 = N3.frac (9581929589974037533375704636184092858000094801) (12656346618385575290911854501020763737762733504081) := rfl
  have hBridge2 : q11EdgeS003G007082E0LogP1 = N3.frac (97887331100475088667401) (3557575946959611330528009) := rfl
  have hBridge3 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt4 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge8 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge10 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge9.trans hBridge8
  have hInt11 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12656346618385575290911854501020763737762733504081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97887331100475088667401 : Int) * (97887331100475088667401 : Int) * (12656346618385575290911854501020763737762733504081 : Int) = (9581929589974037533375704636184092858000094801 : Int) * 3557575946959611330528009 * 3557575946959611330528009 := rfl
  have hBridge15 : (q11EdgeS003G007082E0LogP1 * (q11EdgeS003G007082E0LogY ^ 2)) = N3.frac (9581929589974037533375704636184092858000094801) (12656346618385575290911854501020763737762733504081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12656346618385575290911854501020763737762733504081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12656346618385575290911854501020763737762733504081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9581929589974037533375704636184092858000094801 : Int) * 12656346618385575290911854501020763737762733504081 = (9581929589974037533375704636184092858000094801 : Int) * 12656346618385575290911854501020763737762733504081 := rfl
  have hBridge19 : (q11EdgeS003G007082E0LogP1 * (q11EdgeS003G007082E0LogY ^ 2)) = q11EdgeS003G007082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 1 q11EdgeS003G007082E0LogP1 q11EdgeS003G007082E0LogP2 q11EdgeS003G007082E0LogP1_exact hBridge19
theorem q11EdgeS003G007082E0LogP3_exact : (q11EdgeS003G007082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082E0LogP3 := by
  have hBridge1 : q11EdgeS003G007082E0LogP3 = N3.frac (937949514355228118593405876239876358720874641818496917660938758282201) (45025914305952137626412615258437512354283851400566598798325091992486304729) := rfl
  have hBridge2 : q11EdgeS003G007082E0LogP2 = N3.frac (9581929589974037533375704636184092858000094801) (12656346618385575290911854501020763737762733504081) := rfl
  have hBridge3 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt4 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge8 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge10 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge9.trans hBridge8
  have hInt11 : (12656346618385575290911854501020763737762733504081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45025914305952137626412615258437512354283851400566598798325091992486304729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9581929589974037533375704636184092858000094801 : Int) * (97887331100475088667401 : Int) * (45025914305952137626412615258437512354283851400566598798325091992486304729 : Int) = (937949514355228118593405876239876358720874641818496917660938758282201 : Int) * 12656346618385575290911854501020763737762733504081 * 3557575946959611330528009 := rfl
  have hBridge15 : (q11EdgeS003G007082E0LogP2 * (q11EdgeS003G007082E0LogY ^ 2)) = N3.frac (937949514355228118593405876239876358720874641818496917660938758282201) (45025914305952137626412615258437512354283851400566598798325091992486304729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45025914305952137626412615258437512354283851400566598798325091992486304729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45025914305952137626412615258437512354283851400566598798325091992486304729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (937949514355228118593405876239876358720874641818496917660938758282201 : Int) * 45025914305952137626412615258437512354283851400566598798325091992486304729 = (937949514355228118593405876239876358720874641818496917660938758282201 : Int) * 45025914305952137626412615258437512354283851400566598798325091992486304729 := rfl
  have hBridge19 : (q11EdgeS003G007082E0LogP2 * (q11EdgeS003G007082E0LogY ^ 2)) = q11EdgeS003G007082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 2 q11EdgeS003G007082E0LogP2 q11EdgeS003G007082E0LogP3 q11EdgeS003G007082E0LogP2_exact hBridge19
theorem q11EdgeS003G007082E0LogP4_exact : (q11EdgeS003G007082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082E0LogP4 := by
  have hBridge1 : q11EdgeS003G007082E0LogP4 = N3.frac (91813374667220027045647227730778305737461354133162818461908472656717037940374062524987229601) (160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561) := rfl
  have hBridge2 : q11EdgeS003G007082E0LogP3 = N3.frac (937949514355228118593405876239876358720874641818496917660938758282201) (45025914305952137626412615258437512354283851400566598798325091992486304729) := rfl
  have hBridge3 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt4 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge8 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge10 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge9.trans hBridge8
  have hInt11 : (45025914305952137626412615258437512354283851400566598798325091992486304729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (937949514355228118593405876239876358720874641818496917660938758282201 : Int) * (97887331100475088667401 : Int) * (160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561 : Int) = (91813374667220027045647227730778305737461354133162818461908472656717037940374062524987229601 : Int) * 45025914305952137626412615258437512354283851400566598798325091992486304729 * 3557575946959611330528009 := rfl
  have hBridge15 : (q11EdgeS003G007082E0LogP3 * (q11EdgeS003G007082E0LogY ^ 2)) = N3.frac (91813374667220027045647227730778305737461354133162818461908472656717037940374062524987229601) (160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91813374667220027045647227730778305737461354133162818461908472656717037940374062524987229601 : Int) * 160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561 = (91813374667220027045647227730778305737461354133162818461908472656717037940374062524987229601 : Int) * 160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561 := rfl
  have hBridge19 : (q11EdgeS003G007082E0LogP3 * (q11EdgeS003G007082E0LogY ^ 2)) = q11EdgeS003G007082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 3 q11EdgeS003G007082E0LogP3 q11EdgeS003G007082E0LogP4 q11EdgeS003G007082E0LogP3_exact hBridge19
theorem q11EdgeS003G007082E0LogP5_exact : (q11EdgeS003G007082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082E0LogP5 := by
  have hBridge1 : q11EdgeS003G007082E0LogP5 = N3.frac (8987366205502138597788463289166173394840074683952633368289888667767786708634368859922151238285268727275681910937001) (569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049) := rfl
  have hBridge2 : q11EdgeS003G007082E0LogP4 = N3.frac (91813374667220027045647227730778305737461354133162818461908472656717037940374062524987229601) (160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561) := rfl
  have hBridge3 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt4 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge8 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge10 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge9.trans hBridge8
  have hInt11 : (160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91813374667220027045647227730778305737461354133162818461908472656717037940374062524987229601 : Int) * (97887331100475088667401 : Int) * (569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049 : Int) = (8987366205502138597788463289166173394840074683952633368289888667767786708634368859922151238285268727275681910937001 : Int) * 160183109724719986982381900005166202588590073321072232956646991081305403002503415019641680843654561 * 3557575946959611330528009 := rfl
  have hBridge15 : (q11EdgeS003G007082E0LogP4 * (q11EdgeS003G007082E0LogY ^ 2)) = N3.frac (8987366205502138597788463289166173394840074683952633368289888667767786708634368859922151238285268727275681910937001) (569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8987366205502138597788463289166173394840074683952633368289888667767786708634368859922151238285268727275681910937001 : Int) * 569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049 = (8987366205502138597788463289166173394840074683952633368289888667767786708634368859922151238285268727275681910937001 : Int) * 569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049 := rfl
  have hBridge19 : (q11EdgeS003G007082E0LogP4 * (q11EdgeS003G007082E0LogY ^ 2)) = q11EdgeS003G007082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 4 q11EdgeS003G007082E0LogP4 q11EdgeS003G007082E0LogP5 q11EdgeS003G007082E0LogP4_exact hBridge19
theorem q11EdgeS003G007082E0LogP6_exact : (q11EdgeS003G007082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082E0LogP6 := by
  have hBridge1 : q11EdgeS003G007082E0LogP6 = N3.frac (879749291479208278513825826687283185770462988775400350529810945630268804719704142439449440648514202627708406526101511148251720972353404401) (2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441) := rfl
  have hBridge2 : q11EdgeS003G007082E0LogP5 = N3.frac (8987366205502138597788463289166173394840074683952633368289888667767786708634368859922151238285268727275681910937001) (569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049) := rfl
  have hBridge3 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hInt4 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge8 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge10 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge9.trans hBridge8
  have hInt11 : (569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8987366205502138597788463289166173394840074683952633368289888667767786708634368859922151238285268727275681910937001 : Int) * (97887331100475088667401 : Int) * (2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441 : Int) = (879749291479208278513825826687283185770462988775400350529810945630268804719704142439449440648514202627708406526101511148251720972353404401 : Int) * 569863578265856034325007577412542415299796010078337075442106294801912512104778164081999641258883608085710565602353331099049 * 3557575946959611330528009 := rfl
  have hBridge15 : (q11EdgeS003G007082E0LogP5 * (q11EdgeS003G007082E0LogY ^ 2)) = N3.frac (879749291479208278513825826687283185770462988775400350529810945630268804719704142439449440648514202627708406526101511148251720972353404401) (2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (879749291479208278513825826687283185770462988775400350529810945630268804719704142439449440648514202627708406526101511148251720972353404401 : Int) * 2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441 = (879749291479208278513825826687283185770462988775400350529810945630268804719704142439449440648514202627708406526101511148251720972353404401 : Int) * 2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441 := rfl
  have hBridge19 : (q11EdgeS003G007082E0LogP5 * (q11EdgeS003G007082E0LogY ^ 2)) = q11EdgeS003G007082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0LogY ^ 2) 5 q11EdgeS003G007082E0LogP5 q11EdgeS003G007082E0LogP6 q11EdgeS003G007082E0LogP5_exact hBridge19
def q11EdgeS003G007082E0LogPositive : QI := ⟨((1918200901761 : Rat) / 1099511627776), ((1918200902089 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082E0LogPositive_exact : logPos q11EdgeS003G007082E0LogArgument q11EdgeS003G007082E0LogK = q11EdgeS003G007082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082E0LogArgument q11EdgeS003G007082E0LogK q11EdgeS003G007082E0LogDown q11EdgeS003G007082E0LogUp q11EdgeS003G007082E0LogY q11EdgeS003G007082E0LogH0 q11EdgeS003G007082E0LogP6 q11EdgeS003G007082E0LogPositive
    q11EdgeS003G007082E0LogDown_exact q11EdgeS003G007082E0LogUp_exact q11EdgeS003G007082E0LogY_exact q11EdgeS003G007082E0LogH0_exact q11EdgeS003G007082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E0LogDown = N3.frac (786642116477) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082E0LogUp = N3.frac (393321058239) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G007082E0LogY = N3.frac (-312869511299) (1886153744253) := rfl
  have hBridge7 : q11EdgeS003G007082E0LogH0 = N3.frac (24604846532456233808961945169082434049028838740117578768531712306086274145396560823530843647539028704919434121985899417434252) (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985) := rfl
  have hBridge8 : q11EdgeS003G007082E0LogP6 = N3.frac (879749291479208278513825826687283185770462988775400350529810945630268804719704142439449440648514202627708406526101511148251720972353404401) (2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (786642116477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786642116476 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1886153744253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1886153744252 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-312869511299 : Int) * 1 < (0 : Int) * 1886153744253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312869511298 rfl
  have hBridge16 : q11EdgeS003G007082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082E0LogY) = N3.frac (312869511299) (1886153744253) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-312869511299) (1886153744253))
  have hInt18 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-312869511299 : Int) * (24604846532456233808961945169082434049028838740117578768531712306086274145396560823530843647539028704919434121985899417434252 : Int) * (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 : Int) = (-7698106310196476613916005111539255065165050582178065735109655068988876895201960855413424031658714514937276230913353502101623223703613348 : Int) * 1886153744253 * 24377497514706063690569768589314314432269051542239974893912324833192924128926621463507762431630021012555396417434003608125985 := rfl
  have hBridge22 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0) = N3.frac (-7698106310196476613916005111539255065165050582178065735109655068988876895201960855413424031658714514937276230913353502101623223703613348) (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7698106310196476613916005111539255065165050582178065735109655068988876895201960855413424031658714514937276230913353502101623223703613348 : Int) * (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 : Int) = (-15396212620392953227832010223078510130330101164356131470219310137977753790403921710826848063317429029874552461826707004203246447407226696 : Int) * 1 * 45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) = N3.frac (-15396212620392953227832010223078510130330101164356131470219310137977753790403921710826848063317429029874552461826707004203246447407226696) (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3823861651629356064842560515653845038058919886241596667905619953070519513437953517265361405088735276041543896994385148123853865534286198772183194104906757254573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312869511299 : Int) * (879749291479208278513825826687283185770462988775400350529810945630268804719704142439449440648514202627708406526101511148251720972353404401 : Int) * (3823861651629356064842560515653845038058919886241596667905619953070519513437953517265361405088735276041543896994385148123853865534286198772183194104906757254573 : Int) = (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899 : Int) * 1886153744253 * 2027332959086945367372747604454316367824137375930734261392821106601231428283739083100733392316851201386147736556776556585404947094375752625447763441 := rfl
  have hBridge32 : ((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) = N3.frac (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899) (3823861651629356064842560515653845038058919886241596667905619953070519513437953517265361405088735276041543896994385148123853865534286198772183194104906757254573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1886153744253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-312869511299 : Int) * (-312869511299 : Int) * (3557575946959611330528009 : Int) = (97887331100475088667401 : Int) * 1886153744253 * 1886153744253 := rfl
  have hBridge37 : (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) = N3.frac (97887331100475088667401) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082E0LogY ^ 2) = (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogY) := pow_two q11EdgeS003G007082E0LogY
  have hBridge39 : (q11EdgeS003G007082E0LogY ^ 2) = N3.frac (97887331100475088667401) (3557575946959611330528009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3557575946959611330528009 - (97887331100475088667401 : Int) * 1) * (3557575946959611330528009 : Int) = (3459688615859136241860608 : Int) * 1 * 3557575946959611330528009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2)) = N3.frac (3459688615859136241860608) (3557575946959611330528009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3823861651629356064842560515653845038058919886241596667905619953070519513437953517265361405088735276041543896994385148123853865534286198772183194104906757254573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3557575946959611330528009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3718647422290037404425506833673232471078218943626140581941285156729394204622430611277516582554942411176933675379107679265138236227137647716680617867432087781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3459688615859136241860608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899 : Int) * 3557575946959611330528009 * (3718647422290037404425506833673232471078218943626140581941285156729394204622430611277516582554942411176933675379107679265138236227137647716680617867432087781376 : Int) = (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899 : Int) * 3823861651629356064842560515653845038058919886241596667905619953070519513437953517265361405088735276041543896994385148123853865534286198772183194104906757254573 * (3459688615859136241860608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))) = N3.frac (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899) (3718647422290037404425506833673232471078218943626140581941285156729394204622430611277516582554942411176933675379107679265138236227137647716680617867432087781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3718647422290037404425506833673232471078218943626140581941285156729394204622430611277516582554942411176933675379107679265138236227137647716680617867432087781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899 : Int) * (1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688 : Int) = (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899 : Int) * 1 * 3718647422290037404425506833673232471078218943626140581941285156729394204622430611277516582554942411176933675379107679265138236227137647716680617867432087781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2)))) = N3.frac (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899) (1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G007082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G007082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G007082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((393321058239 : Int) * 1099511627776 - (786642116477 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G007082E0LogUp - q11EdgeS003G007082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (786642116477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (786642116477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (786642116477 : Int) = (1 : Int) * 1099511627776 * (786642116477 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082E0LogUp - q11EdgeS003G007082E0LogDown) / q11EdgeS003G007082E0LogDown) = N3.frac (1) (786642116477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14608972016139432660243062560859127564950145849959838000483620258579762946730977401447386574322988043909382296132208739970185928035183616029816713050626059141120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15396212620392953227832010223078510130330101164356131470219310137977753790403921710826848063317429029874552461826707004203246447407226696 : Int) * 1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688 - (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899 : Int) * 45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205) * (14608972016139432660243062560859127564950145849959838000483620258579762946730977401447386574322988043909382296132208739970185928035183616029816713050626059141120 : Int) = (-4891784836561452398051361520895651675753907300408649600116081427176852787752647933114294778093747728832090280958878294174677209896817702890357345960824384512579 : Int) * 45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 * 1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) = N3.frac (-4891784836561452398051361520895651675753907300408649600116081427176852787752647933114294778093747728832090280958878294174677209896817702890357345960824384512579) (14608972016139432660243062560859127564950145849959838000483620258579762946730977401447386574322988043909382296132208739970185928035183616029816713050626059141120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14608972016139432660243062560859127564950145849959838000483620258579762946730977401447386574322988043909382296132208739970185928035183616029816713050626059141120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1393220140088980928444200759969628101820959649082168388412820840700126928971383800644625337059305958167017202008458017346399872592466699221593543343603712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4891784836561452398051361520895651675753907300408649600116081427176852787752647933114294778093747728832090280958878294174677209896817702890357345960824384512579 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 14608972016139432660243062560859127564950145849959838000483620258579762946730977401447386574322988043909382296132208739970185928035183616029816713050626059141120) * (1393220140088980928444200759969628101820959649082168388412820840700126928971383800644625337059305958167017202008458017346399872592466699221593543343603712000000000000000000000 : Int) = (2430602880004607236405871971248389012447961019722985688797494742079871531584251252823068950474609897958022583388091072847524681673975568227338214870794438107753256048089345837 : Int) * 14608972016139432660243062560859127564950145849959838000483620258579762946730977401447386574322988043909382296132208739970185928035183616029816713050626059141120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) + ((q11EdgeS003G007082E0LogK : Rat) * L2.lo)) = N3.frac (2430602880004607236405871971248389012447961019722985688797494742079871531584251252823068950474609897958022583388091072847524681673975568227338214870794438107753256048089345837) (1393220140088980928444200759969628101820959649082168388412820840700126928971383800644625337059305958167017202008458017346399872592466699221593543343603712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15396212620392953227832010223078510130330101164356131470219310137977753790403921710826848063317429029874552461826707004203246447407226696 : Int) * 1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688 + (275246730890741398918055768410454962430024586087126430143335246290203260474658699720896432194319544206591790786095402080618916278855918724859785826899 : Int) * 45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205) * (102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840 : Int) = (-34242493825653026388377976765283427205127305235557842731228662674471092422346176879587606477357626560449482103987051072752246240409643129558350361991194250629163 : Int) * 45979708212881043960691260631662944012314027533088972832805447940030827502880695579284360713748972050832427276323848071987138344293714205 * 1859323711145018702212753416836616235539109471813070290970642578364697102311215305638758291277471205588466837689553839632569118113568823858340308933716043890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) = N3.frac (-34242493825653026388377976765283427205127305235557842731228662674471092422346176879587606477357626560449482103987051072752246240409643129558350361991194250629163) (102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (786642116477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34242493825653026388377976765283427205127305235557842731228662674471092422346176879587606477357626560449482103987051072752246240409643129558350361991194250629163 : Int) * 786642116477 + (1 : Int) * 102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840) * (102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840 : Int) = (-34242493825523027241407607287231180131065112462463317662367958033331805611027497710840802589834896654043201219133474666988370872680892192595254823408548435251243 : Int) * 102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840 * 786642116477 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) + ((q11EdgeS003G007082E0LogUp - q11EdgeS003G007082E0LogDown) / q11EdgeS003G007082E0LogDown)) = N3.frac (-34242493825523027241407607287231180131065112462463317662367958033331805611027497710840802589834896654043201219133474666988370872680892192595254823408548435251243) (102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9752540980622866499109405319787396712746717543575178718889745884900888502799686604512377359415141707169120414059206121424799108147266894551154803405225984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34242493825523027241407607287231180131065112462463317662367958033331805611027497710840802589834896654043201219133474666988370872680892192595254823408548435251243 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840) * (9752540980622866499109405319787396712746717543575178718889745884900888502799686604512377359415141707169120414059206121424799108147266894551154803405225984000000000000000000000 : Int) = (17014220162932101456810509141925798672031561388909218991323956898377929351656469608688697836456604610299876218180849559527214953192095803379543134932616379127761805147720005061 : Int) * 102262804112976028621701437926013892954651020949718866003385341810058340627116841810131706020260916307365676072925461179791301496246285312208716991354382413987840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) + ((q11EdgeS003G007082E0LogUp - q11EdgeS003G007082E0LogDown) / q11EdgeS003G007082E0LogDown)) + ((q11EdgeS003G007082E0LogK : Rat) * L2.hi)) = N3.frac (17014220162932101456810509141925798672031561388909218991323956898377929351656469608688697836456604610299876218180849559527214953192095803379543134932616379127761805147720005061) (9752540980622866499109405319787396712746717543575178718889745884900888502799686604512377359415141707169120414059206121424799108147266894551154803405225984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1393220140088980928444200759969628101820959649082168388412820840700126928971383800644625337059305958167017202008458017346399872592466699221593543343603712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1918200901761 : Int) * 1393220140088980928444200759969628101820959649082168388412820840700126928971383800644625337059305958167017202008458017346399872592466699221593543343603712000000000000000000000 ≤ (2430602880004607236405871971248389012447961019722985688797494742079871531584251252823068950474609897958022583388091072847524681673975568227338214870794438107753256048089345837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629341158972226367307938009559222248007316653764971730323225757094288517112082415072995769654129638985443416941642285923982256671295851161362736316131011598833575922879168512 rfl
  have hInt115 : (2430602880004607236405871971248389012447961019722985688797494742079871531584251252823068950474609897958022583388091072847524681673975568227338214870794438107753256048089345837 : Int) * 1099511627776 < ((1918200901761 : Int)+1) * 1393220140088980928444200759969628101820959649082168388412820840700126928971383800644625337059305958167017202008458017346399872592466699221593543343603712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763878981116754561136262750410405853813642995317196658089595083605838411859301385571629567405176319181573785066815731422417615921170848060230807027472700401166424077120831487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) + ((q11EdgeS003G007082E0LogK : Rat) * L2.lo))) = N3.frac (1918200901761) 1099511627776 := root129_rdn_cert (1918200901761 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9752540980622866499109405319787396712746717543575178718889745884900888502799686604512377359415141707169120414059206121424799108147266894551154803405225984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1918200902089 : Int)-1) * 9752540980622866499109405319787396712746717543575178718889745884900888502799686604512377359415141707169120414059206121424799108147266894551154803405225984000000000000000000000 < (17014220162932101456810509141925798672031561388909218991323956898377929351656469608688697836456604610299876218180849559527214953192095803379543134932616379127761805147720005061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3744163030048134800753414530401827219603499023325948450811170929066663071451968824618548278683921117471564788159409053823676511056398474928266367027078857569758899699068174335 rfl
  have hInt119 : (17014220162932101456810509141925798672031561388909218991323956898377929351656469608688697836456604610299876218180849559527214953192095803379543134932616379127761805147720005061 : Int) * 1099511627776 ≤ (1918200902089 : Int) * 9752540980622866499109405319787396712746717543575178718889745884900888502799686604512377359415141707169120414059206121424799108147266894551154803405225984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6008377950574731698355990789385569493143218520249230268078574955834225431347717779893829080731220589697555625899797067601122597090868419622888436378147126430241100300931825664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) + ((q11EdgeS003G007082E0LogUp - q11EdgeS003G007082E0LogDown) / q11EdgeS003G007082E0LogDown)) + ((q11EdgeS003G007082E0LogK : Rat) * L2.hi))) = N3.frac (1918200902089) 1099511627776 := root129_rup_cert (1918200902089 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082E0LogPositive.lo = N3.frac (1918200901761) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G007082E0LogPositive.hi = N3.frac (1918200902089) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1918200901761 : Int) * 1099511627776 = (1918200901761 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) + ((q11EdgeS003G007082E0LogK : Rat) * L2.lo))) = q11EdgeS003G007082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1918200902089 : Int) * 1099511627776 = (1918200902089 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082E0LogY * q11EdgeS003G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082E0LogY) * q11EdgeS003G007082E0LogP6) / ((1 : Rat) - (q11EdgeS003G007082E0LogY ^ 2))))) + ((q11EdgeS003G007082E0LogUp - q11EdgeS003G007082E0LogDown) / q11EdgeS003G007082E0LogDown)) + ((q11EdgeS003G007082E0LogK : Rat) * L2.hi))) = q11EdgeS003G007082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082E0LogValue : QI := ⟨((1918200901761 : Rat) / 1099511627776), ((1918200902089 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082E0LogValue_exact : logI q11EdgeS003G007082E0LogArgument = q11EdgeS003G007082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082E0LogArgument q11EdgeS003G007082E0LogK q11EdgeS003G007082E0LogPositive q11EdgeS003G007082E0LogValue q11EdgeS003G007082E0LogK_exact q11EdgeS003G007082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E0LogArgument = N3.frac (145856930287588126856948296481345323279897681) (25483537475869766202967303309095342025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt7 : (0 : Int) * 25483537475869766202967303309095342025000000 < (145856930287588126856948296481345323279897681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145856930287588126856948296481345323279897680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082E0LogPositive.lo = N3.frac (1918200901761) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G007082E0LogPositive.hi = N3.frac (1918200902089) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G007082E0LogValue.lo = N3.frac (1918200901761) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G007082E0LogValue.hi = N3.frac (1918200902089) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1918200901761 : Int) * 1099511627776 = (1918200901761 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G007082E0LogPositive.lo = q11EdgeS003G007082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1918200902089 : Int) * 1099511627776 = (1918200902089 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G007082E0LogPositive.hi = q11EdgeS003G007082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082E0AtanMagnitude : Rat := ((12024772049580654828041 : Rat) / 1123293124350000000000)
def q11EdgeS003G007082E0AtanReduced : Rat := ((1123293124350000000000 : Rat) / 12024772049580654828041)
def q11EdgeS003G007082E0AtanRatio : Rat := ((1123293124350000000000 : Rat) / 12024772049580654828041)
def q11EdgeS003G007082E0AtanDown : Rat := ((51355395617 : Rat) / 549755813888)
def q11EdgeS003G007082E0AtanUp : Rat := ((102710791235 : Rat) / 1099511627776)
def q11EdgeS003G007082E0AtanIndex : Nat := 0
theorem q11EdgeS003G007082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082E0AtanArgument = q11EdgeS003G007082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082E0AtanArgument = N3.frac (12024772049580654828041) (1123293124350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (0 : Int) * 1123293124350000000000 ≤ (12024772049580654828041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024772049580654828041 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082E0AtanMagnitude = N3.frac (12024772049580654828041) (1123293124350000000000) := rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12024772049580654828041 : Int) * 1123293124350000000000 = (12024772049580654828041 : Int) * 1123293124350000000000 := rfl
  have hBridge11 : q11EdgeS003G007082E0AtanArgument = q11EdgeS003G007082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082E0AtanMagnitude = q11EdgeS003G007082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G007082E0AtanMagnitude = N3.frac (12024772049580654828041) (1123293124350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt5 : (1 : Int) * 1123293124350000000000 < (12024772049580654828041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10901478925230654828040 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1123293124350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1123293124350000000000 * (12024772049580654828041 : Int) = (1123293124350000000000 : Int) * 1 * (12024772049580654828041 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082E0AtanMagnitude) = N3.frac (1123293124350000000000) (12024772049580654828041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082E0AtanReduced = N3.frac (1123293124350000000000) (12024772049580654828041) := rfl
  have hInt14 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123293124350000000000 : Int) * 12024772049580654828041 = (1123293124350000000000 : Int) * 12024772049580654828041 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082E0AtanMagnitude) = q11EdgeS003G007082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082E0AtanIndex_exact : atIdx q11EdgeS003G007082E0AtanReduced = q11EdgeS003G007082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G007082E0AtanReduced = N3.frac (1123293124350000000000) (12024772049580654828041) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12024772049580654828041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12024772049580654828040 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1123293124350000000000 : Int) * 8 < (1 : Int) * 12024772049580654828041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3038427054780654828040 rfl
  have hBridge13 : q11EdgeS003G007082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082E0AtanIndex]
theorem q11EdgeS003G007082E0AtanRatio_exact : (q11EdgeS003G007082E0AtanReduced - (q11EdgeS003G007082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082E0AtanReduced * ((q11EdgeS003G007082E0AtanIndex : Rat) / 4)) = q11EdgeS003G007082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G007082E0AtanReduced = N3.frac (1123293124350000000000) (12024772049580654828041) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1123293124350000000000 : Int) * 1 - (0 : Int) * 12024772049580654828041) * (12024772049580654828041 : Int) = (1123293124350000000000 : Int) * 12024772049580654828041 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082E0AtanReduced - ((q11EdgeS003G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1123293124350000000000) (12024772049580654828041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123293124350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12024772049580654828041 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082E0AtanReduced * ((q11EdgeS003G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082E0AtanReduced * ((q11EdgeS003G007082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1123293124350000000000 : Int) * 1 * (12024772049580654828041 : Int) = (1123293124350000000000 : Int) * 12024772049580654828041 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082E0AtanReduced - ((q11EdgeS003G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082E0AtanReduced * ((q11EdgeS003G007082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1123293124350000000000) (12024772049580654828041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082E0AtanRatio = N3.frac (1123293124350000000000) (12024772049580654828041) := rfl
  have hInt35 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12024772049580654828041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1123293124350000000000 : Int) * 12024772049580654828041 = (1123293124350000000000 : Int) * 12024772049580654828041 := rfl
  have hBridge38 : ((q11EdgeS003G007082E0AtanReduced - ((q11EdgeS003G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082E0AtanReduced * ((q11EdgeS003G007082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082E0AtanDown_exact : rdn q11EdgeS003G007082E0AtanRatio = q11EdgeS003G007082E0AtanDown := by
  have hBridge1 : q11EdgeS003G007082E0AtanRatio = N3.frac (1123293124350000000000) (12024772049580654828041) := rfl
  have hInt2 : 0 < (12024772049580654828041 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102710791234 : Int) * 12024772049580654828041 ≤ (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2740346657666679807406 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 < ((102710791234 : Int)+1) * 12024772049580654828041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9284425391913975020634 rfl
  have hBridge5 : (rdn q11EdgeS003G007082E0AtanRatio) = N3.frac (102710791234) 1099511627776 := root129_rdn_cert (102710791234 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102710791234 : Int) * 549755813888 = (51355395617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082E0AtanRatio) = q11EdgeS003G007082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082E0AtanUp_exact : rup q11EdgeS003G007082E0AtanRatio = q11EdgeS003G007082E0AtanUp := by
  have hBridge1 : q11EdgeS003G007082E0AtanRatio = N3.frac (1123293124350000000000) (12024772049580654828041) := rfl
  have hInt2 : 0 < (12024772049580654828041 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102710791235 : Int)-1) * 12024772049580654828041 < (1123293124350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2740346657666679807405 rfl
  have hInt4 : (1123293124350000000000 : Int) * 1099511627776 ≤ (102710791235 : Int) * 12024772049580654828041 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9284425391913975020635 rfl
  have hBridge5 : (rup q11EdgeS003G007082E0AtanRatio) = N3.frac (102710791235) 1099511627776 := root129_rup_cert (102710791235 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082E0AtanUp = N3.frac (102710791235) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102710791235 : Int) * 1099511627776 = (102710791235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082E0AtanRatio) = q11EdgeS003G007082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082E0AtanH0 : Rat := ((8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G007082E0AtanH1 : Rat := ((9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G007082E0AtanH2 : Rat := ((19013194928859782385997419261591081556743247965037386233923084209388860037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G007082E0AtanH3 : Rat := ((8982103033362917903726408420405323398949192888255 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G007082E0AtanH4 : Rat := ((3300809614009422985145783 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G007082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082E0AtanP1 : Rat := ((2637376658978582810689 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G007082E0AtanP2 : Rat := ((6955755641325031890620027312099983212654721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G007082E0AtanP3 : Rat := ((18344947573989242205380586647990482629236158770131790869465112769 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G007082E0AtanP4 : Rat := ((48382536541825005694475945657347080973448145054967123757290238734292663161516363587841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G007082E0AtanP5 : Rat := ((127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G007082E0AtanP6 : Rat := ((336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G007082E0AtanH6_exact : hsum (-q11EdgeS003G007082E0AtanDown ^ 2) 6 0 = q11EdgeS003G007082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge8 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (-2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082E0AtanH5_exact : hsum (-q11EdgeS003G007082E0AtanDown ^ 2) 5 1 = q11EdgeS003G007082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge8 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (-2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2637376658978582810689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH6)) = q11EdgeS003G007082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E0AtanDown ^ 2) 5 0 q11EdgeS003G007082E0AtanH6 q11EdgeS003G007082E0AtanH5 q11EdgeS003G007082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_949b385a8eb1433b : q11EdgeS003G007082E0AtanH4 = N3.frac (3300809614009422985145783) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanH4_exact : hsum (-q11EdgeS003G007082E0AtanDown ^ 2) 4 2 = q11EdgeS003G007082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge8 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (-2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E0AtanH4 = N3.frac (3300809614009422985145783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_949b385a8eb1433b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2637376658978582810689 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2637376658978582810689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH5) = N3.frac (-2637376658978582810689) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2637376658978582810689 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300809614009422985145783 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH5)) = N3.frac (3300809614009422985145783) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300809614009422985145783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300809614009422985145783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH5)) = q11EdgeS003G007082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E0AtanDown ^ 2) 4 1 q11EdgeS003G007082E0AtanH5 q11EdgeS003G007082E0AtanH4 q11EdgeS003G007082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa24c30f504daa9b : q11EdgeS003G007082E0AtanH3 = N3.frac (8982103033362917903726408420405323398949192888255) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanH3_exact : hsum (-q11EdgeS003G007082E0AtanDown ^ 2) 3 3 = q11EdgeS003G007082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge8 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (-2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E0AtanH3 = N3.frac (8982103033362917903726408420405323398949192888255) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aa24c30f504daa9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E0AtanH4 = N3.frac (3300809614009422985145783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_949b385a8eb1433b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2637376658978582810689 : Int) * (3300809614009422985145783 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8705478231720557522698783146668255024555674487 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH4) = N3.frac (-8705478231720557522698783146668255024555674487) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8705478231720557522698783146668255024555674487 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8982103033362917903726408420405323398949192888255 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH4)) = N3.frac (8982103033362917903726408420405323398949192888255) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8982103033362917903726408420405323398949192888255 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8982103033362917903726408420405323398949192888255 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH4)) = q11EdgeS003G007082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E0AtanDown ^ 2) 3 2 q11EdgeS003G007082E0AtanH4 q11EdgeS003G007082E0AtanH3 q11EdgeS003G007082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7fe6c9b62e833568 : q11EdgeS003G007082E0AtanH2 = N3.frac (19013194928859782385997419261591081556743247965037386233923084209388860037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanH2_exact : hsum (-q11EdgeS003G007082E0AtanDown ^ 2) 2 4 = q11EdgeS003G007082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge8 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (-2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E0AtanH2 = N3.frac (19013194928859782385997419261591081556743247965037386233923084209388860037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7fe6c9b62e833568
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E0AtanH3 = N3.frac (8982103033362917903726408420405323398949192888255) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aa24c30f504daa9b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2637376658978582810689 : Int) * (8982103033362917903726408420405323398949192888255 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-23689188888732086554344797728166599490245221163785059397486587796557695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH3) = N3.frac (-23689188888732086554344797728166599490245221163785059397486587796557695) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-23689188888732086554344797728166599490245221163785059397486587796557695 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19013194928859782385997419261591081556743247965037386233923084209388860037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH3)) = N3.frac (19013194928859782385997419261591081556743247965037386233923084209388860037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19013194928859782385997419261591081556743247965037386233923084209388860037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19013194928859782385997419261591081556743247965037386233923084209388860037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH3)) = q11EdgeS003G007082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E0AtanDown ^ 2) 2 3 q11EdgeS003G007082E0AtanH3 q11EdgeS003G007082E0AtanH2 q11EdgeS003G007082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d91b6127ff74a628 : q11EdgeS003G007082E0AtanH1 = N3.frac (9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanH1_exact : hsum (-q11EdgeS003G007082E0AtanDown ^ 2) 1 5 = q11EdgeS003G007082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge8 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (-2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E0AtanH1 = N3.frac (9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d91b6127ff74a628
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E0AtanH2 = N3.frac (19013194928859782385997419261591081556743247965037386233923084209388860037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7fe6c9b62e833568
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2637376658978582810689 : Int) * (19013194928859782385997419261591081556743247965037386233923084209388860037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-50144956517984746353450586858022163696437092214068839785428435084969092091476200403973088535493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH2) = N3.frac (-50144956517984746353450586858022163696437092214068839785428435084969092091476200403973088535493) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-50144956517984746353450586858022163696437092214068839785428435084969092091476200403973088535493 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH2)) = N3.frac (9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH2)) = q11EdgeS003G007082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E0AtanDown ^ 2) 1 4 q11EdgeS003G007082E0AtanH2 q11EdgeS003G007082E0AtanH1 q11EdgeS003G007082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0ecd79c1c8fa93f8 : q11EdgeS003G007082E0AtanH0 = N3.frac (8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanH0_exact : hsum (-q11EdgeS003G007082E0AtanDown ^ 2) 0 6 = q11EdgeS003G007082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge8 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (-2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082E0AtanH0 = N3.frac (8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ecd79c1c8fa93f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082E0AtanH1 = N3.frac (9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d91b6127ff74a628
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2637376658978582810689 : Int) * (9586827803203308789452213751524136790858733702012235649624075693956686311332898156144937889635387 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-25284075881815329126917650427583295745429558879548050120772507447144249939373328726476737646576648721495375091856251643 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH1) = N3.frac (-25284075881815329126917650427583295745429558879548050120772507447144249939373328726476737646576648721495375091856251643) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-25284075881815329126917650427583295745429558879548050120772507447144249939373328726476737646576648721495375091856251643 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH1)) = N3.frac (8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082E0AtanDown ^ 2)) * q11EdgeS003G007082E0AtanH1)) = q11EdgeS003G007082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082E0AtanDown ^ 2) 0 5 q11EdgeS003G007082E0AtanH1 q11EdgeS003G007082E0AtanH0 q11EdgeS003G007082E0AtanH1_exact hBridge33
theorem q11EdgeS003G007082E0AtanP0_exact : (q11EdgeS003G007082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51b0b3d6ee1e47ca : q11EdgeS003G007082E0AtanP1 = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanP1_exact : (q11EdgeS003G007082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G007082E0AtanP1 = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_51b0b3d6ee1e47ca
  have hBridge2 : q11EdgeS003G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge10 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2637376658978582810689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E0AtanP0 * (q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2637376658978582810689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2637376658978582810689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E0AtanP0 * (q11EdgeS003G007082E0AtanDown ^ 2)) = q11EdgeS003G007082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0AtanDown ^ 2) 0 q11EdgeS003G007082E0AtanP0 q11EdgeS003G007082E0AtanP1 q11EdgeS003G007082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d84faf8dfedfc40e : q11EdgeS003G007082E0AtanP2 = N3.frac (6955755641325031890620027312099983212654721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanP2_exact : (q11EdgeS003G007082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G007082E0AtanP2 = N3.frac (6955755641325031890620027312099983212654721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d84faf8dfedfc40e
  have hBridge2 : q11EdgeS003G007082E0AtanP1 = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_51b0b3d6ee1e47ca
  have hBridge3 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge10 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2637376658978582810689 : Int) * (2637376658978582810689 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6955755641325031890620027312099983212654721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E0AtanP1 * (q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (6955755641325031890620027312099983212654721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6955755641325031890620027312099983212654721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6955755641325031890620027312099983212654721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E0AtanP1 * (q11EdgeS003G007082E0AtanDown ^ 2)) = q11EdgeS003G007082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0AtanDown ^ 2) 1 q11EdgeS003G007082E0AtanP1 q11EdgeS003G007082E0AtanP2 q11EdgeS003G007082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1d80e0a3256d8b2 : q11EdgeS003G007082E0AtanP3 = N3.frac (18344947573989242205380586647990482629236158770131790869465112769) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanP3_exact : (q11EdgeS003G007082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G007082E0AtanP3 = N3.frac (18344947573989242205380586647990482629236158770131790869465112769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d1d80e0a3256d8b2
  have hBridge2 : q11EdgeS003G007082E0AtanP2 = N3.frac (6955755641325031890620027312099983212654721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d84faf8dfedfc40e
  have hBridge3 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge10 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6955755641325031890620027312099983212654721 : Int) * (2637376658978582810689 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18344947573989242205380586647990482629236158770131790869465112769 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E0AtanP2 * (q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (18344947573989242205380586647990482629236158770131790869465112769) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18344947573989242205380586647990482629236158770131790869465112769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18344947573989242205380586647990482629236158770131790869465112769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E0AtanP2 * (q11EdgeS003G007082E0AtanDown ^ 2)) = q11EdgeS003G007082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0AtanDown ^ 2) 2 q11EdgeS003G007082E0AtanP2 q11EdgeS003G007082E0AtanP3 q11EdgeS003G007082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67e4cdd9be96c8ec : q11EdgeS003G007082E0AtanP4 = N3.frac (48382536541825005694475945657347080973448145054967123757290238734292663161516363587841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanP4_exact : (q11EdgeS003G007082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G007082E0AtanP4 = N3.frac (48382536541825005694475945657347080973448145054967123757290238734292663161516363587841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_67e4cdd9be96c8ec
  have hBridge2 : q11EdgeS003G007082E0AtanP3 = N3.frac (18344947573989242205380586647990482629236158770131790869465112769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d1d80e0a3256d8b2
  have hBridge3 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge10 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18344947573989242205380586647990482629236158770131790869465112769 : Int) * (2637376658978582810689 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (48382536541825005694475945657347080973448145054967123757290238734292663161516363587841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E0AtanP3 * (q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (48382536541825005694475945657347080973448145054967123757290238734292663161516363587841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48382536541825005694475945657347080973448145054967123757290238734292663161516363587841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (48382536541825005694475945657347080973448145054967123757290238734292663161516363587841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E0AtanP3 * (q11EdgeS003G007082E0AtanDown ^ 2)) = q11EdgeS003G007082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0AtanDown ^ 2) 3 q11EdgeS003G007082E0AtanP3 q11EdgeS003G007082E0AtanP4 q11EdgeS003G007082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_853f74e555774639 : q11EdgeS003G007082E0AtanP5 = N3.frac (127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanP5_exact : (q11EdgeS003G007082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G007082E0AtanP5 = N3.frac (127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_853f74e555774639
  have hBridge2 : q11EdgeS003G007082E0AtanP4 = N3.frac (48382536541825005694475945657347080973448145054967123757290238734292663161516363587841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_67e4cdd9be96c8ec
  have hBridge3 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge10 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48382536541825005694475945657347080973448145054967123757290238734292663161516363587841 : Int) * (2637376658978582810689 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E0AtanP4 * (q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E0AtanP4 * (q11EdgeS003G007082E0AtanDown ^ 2)) = q11EdgeS003G007082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0AtanDown ^ 2) 4 q11EdgeS003G007082E0AtanP4 q11EdgeS003G007082E0AtanP5 q11EdgeS003G007082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af4cc33586188ba0 : q11EdgeS003G007082E0AtanP6 = N3.frac (336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanP6_exact : (q11EdgeS003G007082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G007082E0AtanP6 = N3.frac (336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_af4cc33586188ba0
  have hBridge2 : q11EdgeS003G007082E0AtanP5 = N3.frac (127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_853f74e555774639
  have hBridge3 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51355395617 : Int) * (51355395617 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2637376658978582810689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082E0AtanDown ^ 2) = (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanDown) := pow_two q11EdgeS003G007082E0AtanDown
  have hBridge10 : (q11EdgeS003G007082E0AtanDown ^ 2) = N3.frac (2637376658978582810689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127602972577587629336690302897247358866075985743574979122757637335970122037787673378520797874433902125232449 : Int) * (2637376658978582810689 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082E0AtanP5 * (q11EdgeS003G007082E0AtanDown ^ 2)) = N3.frac (336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082E0AtanP5 * (q11EdgeS003G007082E0AtanDown ^ 2)) = q11EdgeS003G007082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082E0AtanDown ^ 2) 5 q11EdgeS003G007082E0AtanP5 q11EdgeS003G007082E0AtanP6 q11EdgeS003G007082E0AtanP5_exact hBridge19
def q11EdgeS003G007082E0AtanSeries : QI := ⟨((1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Rat) / (45045 * 2 ^ 507)), ((1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G007082E0AtanShifted : QI := ⟨((1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Rat) / (45045 * 2 ^ 507)), ((1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G007082E0AtanPositive : QI := ⟨((531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971 : Rat) / (859165191650390625 * 2 ^ 507)), ((531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G007082E0AtanValue : QI := ⟨((406173810927 : Rat) / 274877906944), ((812347621855 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_307dfe9a52eb94e7 : q11EdgeS003G007082E0AtanSeries.lo = N3.frac (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce496d40a69b636f : q11EdgeS003G007082E0AtanSeries.hi = N3.frac (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanSeries_exact : atser q11EdgeS003G007082E0AtanRatio = q11EdgeS003G007082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082E0AtanRatio q11EdgeS003G007082E0AtanDown q11EdgeS003G007082E0AtanUp q11EdgeS003G007082E0AtanH0 q11EdgeS003G007082E0AtanP6 q11EdgeS003G007082E0AtanSeries
    q11EdgeS003G007082E0AtanDown_exact q11EdgeS003G007082E0AtanUp_exact q11EdgeS003G007082E0AtanH0_exact q11EdgeS003G007082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E0AtanDown = N3.frac (51355395617) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G007082E0AtanUp = N3.frac (102710791235) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082E0AtanH0 = N3.frac (8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ecd79c1c8fa93f8
  have hBridge7 : q11EdgeS003G007082E0AtanP6 = N3.frac (336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_af4cc33586188ba0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (51355395617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51355395617 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (51355395617 : Int) * (8712504818230624380988082282180264501669053421738869402963441037878387010107848096460750947036702243783782448038583264517 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (447434131755252389030568698963515712792915595279307186255484106687897647237922316830282242397977257548547726627682189229465893421989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanH0) = N3.frac (447434131755252389030568698963515712792915595279307186255484106687897647237922316830282242397977257548547726627682189229465893421989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51355395617 : Int) * (336537101492413783119390121279644666047457233254891905472392205994079567956647171952903352563718771414151038653235342409886847361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (17282995986941390956359916022077762114051013910693222406105669010213314972190051820525578162675408706702917142228359886466197218429047416737 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanP6) = N3.frac (17282995986941390956359916022077762114051013910693222406105669010213314972190051820525578162675408706702917142228359886466197218429047416737) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17282995986941390956359916022077762114051013910693222406105669010213314972190051820525578162675408706702917142228359886466197218429047416737 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (17282995986941390956359916022077762114051013910693222406105669010213314972190051820525578162675408706702917142228359886466197218429047416737 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanP6) / (13 : Rat)) = N3.frac (17282995986941390956359916022077762114051013910693222406105669010213314972190051820525578162675408706702917142228359886466197218429047416737) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((447434131755252389030568698963515712792915595279307186255484106687897647237922316830282242397977257548547726627682189229465893421989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (17282995986941390956359916022077762114051013910693222406105669010213314972190051820525578162675408706702917142228359886466197218429047416737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanH0) - ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanP6) / (13 : Rat))) = N3.frac (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((447434131755252389030568698963515712792915595279307186255484106687897647237922316830282242397977257548547726627682189229465893421989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (17282995986941390956359916022077762114051013910693222406105669010213314972190051820525578162675408706702917142228359886466197218429047416737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1757972691981339923145018985555712197411851756373548858397153444928280026343580186055930829196695990446505931609355032653117566138534442422251034245119631913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanH0) + ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanP6) / (13 : Rat))) = N3.frac (1757972691981339923145018985555712197411851756373548858397153444928280026343580186055930829196695990446505931609355032653117566138534442422251034245119631913) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((102710791235 : Int) * 549755813888 - (51355395617 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G007082E0AtanUp - q11EdgeS003G007082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1757972691981339923145018985555712197411851756373548858397153444928280026343580186055930829196695990446505931609355032653117566138534442422251034245119631913 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanH0) + ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G007082E0AtanUp - q11EdgeS003G007082E0AtanDown)) = N3.frac (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082E0AtanSeries.lo = N3.frac (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_307dfe9a52eb94e7
  have hBridge52 : q11EdgeS003G007082E0AtanSeries.hi = N3.frac (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce496d40a69b636f
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanH0) - ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanP6) / (13 : Rat))) = q11EdgeS003G007082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanH0) + ((q11EdgeS003G007082E0AtanDown * q11EdgeS003G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G007082E0AtanUp - q11EdgeS003G007082E0AtanDown)) = q11EdgeS003G007082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9fd0f5dab9744639 : q11EdgeS003G007082E0AtanShifted.lo = N3.frac (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_530307742b47acf6 : q11EdgeS003G007082E0AtanShifted.hi = N3.frac (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanShifted_exact : atanS q11EdgeS003G007082E0AtanReduced = q11EdgeS003G007082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082E0AtanReduced q11EdgeS003G007082E0AtanRatio q11EdgeS003G007082E0AtanIndex q11EdgeS003G007082E0AtanSeries q11EdgeS003G007082E0AtanShifted
    q11EdgeS003G007082E0AtanIndex_exact q11EdgeS003G007082E0AtanRatio_exact q11EdgeS003G007082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E0AtanSeries.lo = N3.frac (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_307dfe9a52eb94e7
  have hBridge5 : q11EdgeS003G007082E0AtanSeries.hi = N3.frac (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce496d40a69b636f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082E0AtanSeries.lo) = N3.frac (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082E0AtanSeries.hi) = N3.frac (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082E0AtanShifted.lo = N3.frac (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fd0f5dab9744639
  have hBridge17 : q11EdgeS003G007082E0AtanShifted.hi = N3.frac (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_530307742b47acf6
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082E0AtanSeries.lo) = q11EdgeS003G007082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082E0AtanSeries.hi) = q11EdgeS003G007082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c615870af268a9b4 : q11EdgeS003G007082E0AtanPositive.lo = N3.frac (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_946786c8b8e50d90 : q11EdgeS003G007082E0AtanPositive.hi = N3.frac (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082E0AtanPositive_exact : atanP q11EdgeS003G007082E0AtanMagnitude = q11EdgeS003G007082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082E0AtanMagnitude q11EdgeS003G007082E0AtanReduced q11EdgeS003G007082E0AtanShifted q11EdgeS003G007082E0AtanPositive
    q11EdgeS003G007082E0AtanReduced_exact q11EdgeS003G007082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E0AtanMagnitude = N3.frac (12024772049580654828041) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (1 : Int) * 1123293124350000000000 < (12024772049580654828041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10901478925230654828040 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082E0AtanShifted.lo = N3.frac (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fd0f5dab9744639
  have hBridge24 : q11EdgeS003G007082E0AtanShifted.hi = N3.frac (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_530307742b47acf6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1757972691998505348370725024381711226613027681207831768960671953899282312140250702410317589738483000750765574656339212842615095597558545701605714519975813673 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082E0AtanShifted.hi) = N3.frac (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1757972691981220151982829481716384623193818757482098484870752340897005714057339407783173552137579748189838591027017581437321923604521231675527320946521644503 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082E0AtanShifted.lo) = N3.frac (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082E0AtanPositive.lo = N3.frac (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c615870af268a9b4
  have hBridge46 : q11EdgeS003G007082E0AtanPositive.hi = N3.frac (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_946786c8b8e50d90
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082E0AtanShifted.hi) = q11EdgeS003G007082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082E0AtanShifted.lo) = q11EdgeS003G007082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082E0AtanValue_exact : atanI q11EdgeS003G007082E0AtanArgument = q11EdgeS003G007082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082E0AtanArgument q11EdgeS003G007082E0AtanMagnitude q11EdgeS003G007082E0AtanPositive q11EdgeS003G007082E0AtanValue
    q11EdgeS003G007082E0AtanMagnitude_exact q11EdgeS003G007082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E0AtanArgument = N3.frac (12024772049580654828041) (1123293124350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1123293124350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123293124349999999999 rfl
  have hInt7 : (0 : Int) * 1123293124350000000000 ≤ (12024772049580654828041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024772049580654828041 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082E0AtanPositive.lo = N3.frac (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c615870af268a9b4
  have hBridge10 : q11EdgeS003G007082E0AtanPositive.hi = N3.frac (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_946786c8b8e50d90
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1624695243708 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21119688420818728204549005017526917341122207926900947314197488679147003737028935486953350457048384922210827174484071281260228333586914195159357863455825742201263275114496 rfl
  have hInt13 : (531932539375895132484334465394706703152783323681355175497735775456269600776980732210706673113200622733157744648378615341233793262308092811956159851315523430455411858694971 : Int) * 1099511627776 < ((1624695243708 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 338865370008579979155666155855518013839538536614138733941356367951444663399320100950343771878938804430478847353167157719252934071465350282592555040019374257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G007082E0AtanPositive.lo) = N3.frac (1624695243708) 1099511627776 := root129_rdn_cert (1624695243708 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1624695243710 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23631473723137939604817227795192531818728233163463192335860584139802291821405499733094275221901124978521742840861503614596191374524025787435334603458367210190240871350271 rfl
  have hInt17 : (531932539376224821443117871954121431282388524770406169884968417500704012861292545657127607019578307028215914975888813117474421581712960323728104202873525711439447302118597 : Int) * 1099511627776 ≤ (1624695243710 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336353584706260767755397933077852399361932511377576488919693272490789375314943536704202847114086064374167931686789725385916971030528238690316578300016832789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G007082E0AtanPositive.hi) = N3.frac (1624695243710) 1099511627776 := root129_rup_cert (1624695243710 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082E0AtanValue.lo = N3.frac (406173810927) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G007082E0AtanValue.hi = N3.frac (812347621855) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624695243708 : Int) * 274877906944 = (406173810927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082E0AtanPositive.lo) = q11EdgeS003G007082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624695243710 : Int) * 549755813888 = (812347621855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082E0AtanPositive.hi) = q11EdgeS003G007082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082E0 : EV := ⟨⟨((13529446827 : Rat) / 549755813888), ((13529447023 : Rat) / 549755813888)⟩, ⟨((1918200901761 : Rat) / 2199023255552), ((1918200902089 : Rat) / 2199023255552)⟩, ⟨((406173810927 : Rat) / 274877906944), ((812347621855 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G007082E0AtU_exact : edge q11EdgeS003G007082E0U q11EdgeS003G007082Y = q11EdgeS003G007082E0 := by
  refine q11Edge082_exact q11EdgeS003G007082E0U q11EdgeS003G007082Y q11EdgeS003G007082E0LogArgument q11EdgeS003G007082E0AtanArgument q11EdgeS003G007082E0LogValue q11EdgeS003G007082E0AtanValue q11EdgeS003G007082E0
    q11EdgeS003G007082E0LogArgument_exact q11EdgeS003G007082E0AtanArgument_exact q11EdgeS003G007082E0LogValue_exact q11EdgeS003G007082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082E0U = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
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
  have hInt18 : (0 : Int) * 5048122173231326045000 ≤ (12024772049580654828041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024772049580654828041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082E0LogValue.lo = N3.frac (1918200901761) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G007082E0LogValue.hi = N3.frac (1918200902089) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1918200901761 : Int) * (2199023255552 : Int) = (1918200901761 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.lo) = N3.frac (1918200901761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1918200902089 : Int) * (2199023255552 : Int) = (1918200902089 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.hi) = N3.frac (1918200902089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082E0AtanValue.lo = N3.frac (406173810927) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G007082E0AtanValue.hi = N3.frac (812347621855) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1918200901761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-280822353791 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.lo) - (1 : Rat)) = N3.frac (-280822353791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12024772049580654828041 : Int) * (-280822353791 : Int) * (11100938055803387907065868451840000 : Int) = (-3376824790763466843309581969453431 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3376824790763466843309581969453431) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (406173810927 : Int) * (2168151964024099200598802432 : Int) = (712894139227087499644453125 : Int) * 1009624434646265209 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082E0AtanValue.lo) = N3.frac (712894139227087499644453125) (2168151964024099200598802432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3376824790763466843309581969453431 : Int) * 2168151964024099200598802432 + (712894139227087499644453125 : Int) * 11100938055803387907065868451840000) * (11100938055803387907065868451840000 : Int) = (273193202079221154870018030546569 : Int) * 11100938055803387907065868451840000 * 2168151964024099200598802432 := rfl
  have hBridge57 : ((q11EdgeS003G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E0AtanValue.lo)) = N3.frac (273193202079221154870018030546569) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1918200902089 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-280822353463 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.hi) - (1 : Rat)) = N3.frac (-280822353463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12024772049580654828041 : Int) * (-280822353463 : Int) * (11100938055803387907065868451840000 : Int) = (-3376824786819341611047127185855983 : Int) * 5048122173231326045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3376824786819341611047127185855983) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (812347621855 : Int) * (4336303928048198401197604864 : Int) = (1425788278455930144795703125 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082E0AtanValue.hi) = N3.frac (1425788278455930144795703125) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11100938055803387907065868451840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3376824786819341611047127185855983 : Int) * 4336303928048198401197604864 + (1425788278455930144795703125 : Int) * 11100938055803387907065868451840000) * (11100938055803387907065868451840000 : Int) = (273193206027839559629872814144017 : Int) * 11100938055803387907065868451840000 * 4336303928048198401197604864 := rfl
  have hBridge77 : ((q11EdgeS003G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E0AtanValue.hi)) = N3.frac (273193206027839559629872814144017) (11100938055803387907065868451840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11100938055803387907065868451840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (27058893654 : Int) * 11100938055803387907065868451840000 ≤ (273193202079221154870018030546569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3836768787223144853235591538540544 rfl
  have hInt80 : (273193202079221154870018030546569 : Int) * 1099511627776 < ((27058893654 : Int)+1) * 11100938055803387907065868451840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7264169268580243053830276913299455 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E0AtanValue.lo))) = N3.frac (27058893654) 1099511627776 := root129_rdn_cert (27058893654 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11100938055803387907065868451840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((27058894046 : Int)-1) * 11100938055803387907065868451840000 < (273193206027839559629872814144017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4921838651878832681091302468616191 rfl
  have hInt84 : (273193206027839559629872814144017 : Int) * 1099511627776 ≤ (27058894046 : Int) * 11100938055803387907065868451840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6179099403924555225974565983223808 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E0AtanValue.hi))) = N3.frac (27058894046) 1099511627776 := root129_rup_cert (27058894046 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082E0.g.lo = N3.frac (13529446827) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (27058893654 : Int) * 549755813888 = (13529446827 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E0AtanValue.lo))) = q11EdgeS003G007082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082E0.g.hi = N3.frac (13529447023) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27058894046 : Int) * 549755813888 = (13529447023 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082E0AtanValue.hi))) = q11EdgeS003G007082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082E0.l.lo = N3.frac (1918200901761) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1918200901761 : Int) * 2199023255552 = (1918200901761 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.lo) = q11EdgeS003G007082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082E0.l.hi = N3.frac (1918200902089) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1918200902089 : Int) * 2199023255552 = (1918200902089 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082E0LogValue.hi) = q11EdgeS003G007082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082E0.a.lo = N3.frac (406173810927) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (406173810927 : Int) * 274877906944 = (406173810927 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G007082E0AtanValue.lo = q11EdgeS003G007082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082E0.a.hi = N3.frac (812347621855) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (812347621855 : Int) * 549755813888 = (812347621855 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G007082E0AtanValue.hi = q11EdgeS003G007082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082E0_exact : edge (q11EdgeS003G007082X) q11EdgeS003G007082Y = q11EdgeS003G007082E0 := by
  rw [q11EdgeS003G007082E0U_exact]
  exact q11EdgeS003G007082E0AtU_exact

end Li2Lean.P0.Q11Data
end
