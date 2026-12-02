/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082P05U : Rat := ((3531179042696262568837 : Rat) / 2790012638805830502500)
def q11EdgeS004G013082P05LogArgument : Rat := ((16271363629481432691497999993071498163532569 : Rat) / 7784170524696273616771143988759402506250000)
def q11EdgeS004G013082P05AtanArgument : Rat := ((3531179042696262568837 : Rat) / 1949907228025000000000)
theorem q11EdgeS004G013082P05U_exact : q11EdgeS004G013082X - pinnedEdge 5 = q11EdgeS004G013082P05U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 32 - (28 : Int) * 5580025277611661005000) * (2790012638805830502500 : Int) = (3531179042696262568837 : Int) * 5580025277611661005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G013082X - pinnedEdge 5) = N3.frac (3531179042696262568837) (2790012638805830502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082P05U = N3.frac (3531179042696262568837) (2790012638805830502500) := rfl
  have hInt9 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3531179042696262568837 : Int) * 2790012638805830502500 = (3531179042696262568837 : Int) * 2790012638805830502500 := rfl
  have hBridge12 : (q11EdgeS004G013082X - pinnedEdge 5) = q11EdgeS004G013082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082P05LogArgument_exact : q11EdgeS004G013082P05U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082P05LogArgument := by
  have hBridge1 : q11EdgeS004G013082P05U = N3.frac (3531179042696262568837) (2790012638805830502500) := rfl
  have hInt2 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3531179042696262568837 : Int) * (3531179042696262568837 : Int) * (7784170524696273616771143988759402506250000 : Int) = (12469225431577293346097374993071498163532569 : Int) * 2790012638805830502500 * 2790012638805830502500 := rfl
  have hBridge6 : (q11EdgeS004G013082P05U * q11EdgeS004G013082P05U) = N3.frac (12469225431577293346097374993071498163532569) (7784170524696273616771143988759402506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05U ^ 2) = (q11EdgeS004G013082P05U * q11EdgeS004G013082P05U) := pow_two q11EdgeS004G013082P05U
  have hBridge8 : (q11EdgeS004G013082P05U ^ 2) = N3.frac (12469225431577293346097374993071498163532569) (7784170524696273616771143988759402506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12469225431577293346097374993071498163532569 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 7784170524696273616771143988759402506250000) * (7784170524696273616771143988759402506250000 : Int) = (16271363629481432691497999993071498163532569 : Int) * 7784170524696273616771143988759402506250000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082P05U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (16271363629481432691497999993071498163532569) (7784170524696273616771143988759402506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082P05LogArgument = N3.frac (16271363629481432691497999993071498163532569) (7784170524696273616771143988759402506250000) := rfl
  have hInt23 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16271363629481432691497999993071498163532569 : Int) * 7784170524696273616771143988759402506250000 = (16271363629481432691497999993071498163532569 : Int) * 7784170524696273616771143988759402506250000 := rfl
  have hBridge26 : ((q11EdgeS004G013082P05U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082P05AtanArgument_exact : q11EdgeS004G013082P05U / q11EdgeS004G013082Y = q11EdgeS004G013082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G013082P05U = N3.frac (3531179042696262568837) (2790012638805830502500) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3531179042696262568837 : Int) * 1116005055522332201 * (1949907228025000000000 : Int) = (3531179042696262568837 : Int) * 2790012638805830502500 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082P05U / q11EdgeS004G013082Y) = N3.frac (3531179042696262568837) (1949907228025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082P05AtanArgument = N3.frac (3531179042696262568837) (1949907228025000000000) := rfl
  have hInt10 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3531179042696262568837 : Int) * 1949907228025000000000 = (3531179042696262568837 : Int) * 1949907228025000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082P05U / q11EdgeS004G013082Y) = q11EdgeS004G013082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082P05LogK : Int := 1
def q11EdgeS004G013082P05LogDown : Rat := ((287290621615 : Rat) / 274877906944)
def q11EdgeS004G013082P05LogUp : Rat := ((1149162486461 : Rat) / 1099511627776)
def q11EdgeS004G013082P05LogY : Rat := ((12412714671 : Rat) / 562168528559)
theorem q11EdgeS004G013082P05LogK_exact : logRed q11EdgeS004G013082P05LogArgument = q11EdgeS004G013082P05LogK := by
  have hBridge1 : q11EdgeS004G013082P05LogArgument = N3.frac (16271363629481432691497999993071498163532569) (7784170524696273616771143988759402506250000) := rfl
  have hInt2 : (7784170524696273616771143988759402506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23290414055550174921387581991922666140471 : Int) * 16271363629481432691497999993071498163532569 + (48684287552118980731553143863630356643766 : Int) * 7784170524696273616771143988759402506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082P05LogArgument.num = (16271363629481432691497999993071498163532569 : Int) ∧ q11EdgeS004G013082P05LogArgument.den = (7784170524696273616771143988759402506250000 : Nat) := N3.canonical hInt2 (-23290414055550174921387581991922666140471) (48684287552118980731553143863630356643766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 16271363629481432691497999993071498163532569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16271363629481432691497999993071498163532569 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16271363629481432691497999993071498163532569 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7784170524696273616771143988759402506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7784170524696273616771143988759402506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7784170524696273616771143988759402506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15568341049392547233542287977518805012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16271363629481432691497999993071498163532569 : Int) * 1 * (15568341049392547233542287977518805012500000 : Int) = (16271363629481432691497999993071498163532569 : Int) * 7784170524696273616771143988759402506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082P05LogArgument / pow2z (1 : Int)) = N3.frac (16271363629481432691497999993071498163532569) (15568341049392547233542287977518805012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (15568341049392547233542287977518805012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15568341049392547233542287977518805012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (16271363629481432691497999993071498163532569 : Int) * 3 ≤ (4 : Int) * 15568341049392547233542287977518805012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13459273309125890859675151930860725559402293 rfl
  have hBridge42 : (q11EdgeS004G013082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (15568341049392547233542287977518805012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15568341049392547233542287977518805012499999 rfl
  have hInt45 : (2 : Int) * 15568341049392547233542287977518805012500000 ≤ (16271363629481432691497999993071498163532569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17677408789659203607409424024176884465597707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G013082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16271363629481432691497999993071498163532569 : Int) - (Nat.log2 7784170524696273616771143988759402506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G013082P05LogDown_exact : rdn (q11EdgeS004G013082P05LogArgument / pow2z q11EdgeS004G013082P05LogK) = q11EdgeS004G013082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogArgument = N3.frac (16271363629481432691497999993071498163532569) (7784170524696273616771143988759402506250000) := rfl
  have hInt10 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15568341049392547233542287977518805012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16271363629481432691497999993071498163532569 : Int) * 1 * (15568341049392547233542287977518805012500000 : Int) = (16271363629481432691497999993071498163532569 : Int) * 7784170524696273616771143988759402506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P05LogArgument / pow2z q11EdgeS004G013082P05LogK) = N3.frac (16271363629481432691497999993071498163532569) (15568341049392547233542287977518805012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15568341049392547233542287977518805012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1149162486460 : Int) * 15568341049392547233542287977518805012500000 ≤ (16271363629481432691497999993071498163532569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9108149907096842427605118164278202831036544 rfl
  have hInt18 : (16271363629481432691497999993071498163532569 : Int) * 1099511627776 < ((1149162486460 : Int)+1) * 15568341049392547233542287977518805012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6460191142295704805937169813240602181463455 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082P05LogArgument / pow2z q11EdgeS004G013082P05LogK)) = N3.frac (1149162486460) 1099511627776 := root129_rdn_cert (1149162486460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P05LogDown = N3.frac (287290621615) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149162486460 : Int) * 274877906944 = (287290621615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082P05LogArgument / pow2z q11EdgeS004G013082P05LogK)) = q11EdgeS004G013082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P05LogUp_exact : rup (q11EdgeS004G013082P05LogArgument / pow2z q11EdgeS004G013082P05LogK) = q11EdgeS004G013082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogArgument = N3.frac (16271363629481432691497999993071498163532569) (7784170524696273616771143988759402506250000) := rfl
  have hInt10 : (7784170524696273616771143988759402506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15568341049392547233542287977518805012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16271363629481432691497999993071498163532569 : Int) * 1 * (15568341049392547233542287977518805012500000 : Int) = (16271363629481432691497999993071498163532569 : Int) * 7784170524696273616771143988759402506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P05LogArgument / pow2z q11EdgeS004G013082P05LogK) = N3.frac (16271363629481432691497999993071498163532569) (15568341049392547233542287977518805012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15568341049392547233542287977518805012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1149162486461 : Int)-1) * 15568341049392547233542287977518805012500000 < (16271363629481432691497999993071498163532569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9108149907096842427605118164278202831036543 rfl
  have hInt18 : (16271363629481432691497999993071498163532569 : Int) * 1099511627776 ≤ (1149162486461 : Int) * 15568341049392547233542287977518805012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6460191142295704805937169813240602181463456 rfl
  have hBridge19 : (rup (q11EdgeS004G013082P05LogArgument / pow2z q11EdgeS004G013082P05LogK)) = N3.frac (1149162486461) 1099511627776 := root129_rup_cert (1149162486461 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082P05LogUp = N3.frac (1149162486461) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149162486461 : Int) * 1099511627776 = (1149162486461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082P05LogArgument / pow2z q11EdgeS004G013082P05LogK)) = q11EdgeS004G013082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082P05LogY_exact : logCoordinate q11EdgeS004G013082P05LogDown = q11EdgeS004G013082P05LogY := by
  have hBridge1 : q11EdgeS004G013082P05LogDown = N3.frac (287290621615) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((287290621615 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (12412714671 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082P05LogDown - (1 : Rat)) = N3.frac (12412714671) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((287290621615 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (562168528559 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082P05LogDown + (1 : Rat)) = N3.frac (562168528559) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12412714671 : Int) * 274877906944 * (562168528559 : Int) = (12412714671 : Int) * 274877906944 * (562168528559 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082P05LogDown - (1 : Rat)) / (q11EdgeS004G013082P05LogDown + (1 : Rat))) = N3.frac (12412714671) (562168528559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082P05LogDown = ((q11EdgeS004G013082P05LogDown - (1 : Rat)) / (q11EdgeS004G013082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082P05LogDown = N3.frac (12412714671) (562168528559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt23 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12412714671 : Int) * 562168528559 = (12412714671 : Int) * 562168528559 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082P05LogDown = q11EdgeS004G013082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082P05LogH0 : Rat := ((173419756983488334648113171621411181574297988357597354526252322684146347836347358051105934197208863943644913489053001236 : Rat) / 173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055)
def q11EdgeS004G013082P05LogH1 : Rat := ((548809963575888509006203886682661683820874335478381391680401110288706929991760924378758563248023 : Rat) / 1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965)
def q11EdgeS004G013082P05LogH2 : Rat := ((347330665001039874290232801327105589958525077100912839665257188144147616 : Rat) / 1736048542764523843596711030537179428357678068010339226376479445962695255)
def q11EdgeS004G013082P05LogH3 : Rat := ((1099065349919839887366498254786091837354805813751 : Rat) / 7690540116073318687762734807852651855136411398797)
def q11EdgeS004G013082P05LogH4 : Rat := ((3477754678893636112525460 : Rat) / 31287311995716928663031619)
def q11EdgeS004G013082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P05LogP1 : Rat := ((154075485503658638241 : Rat) / 316033454502191198616481)
def q11EdgeS004G013082P05LogP2 : Rat := ((23739255233188123176515267644778507574081 : Rat) / 99877144364588554386529023478605868248524823361)
def q11EdgeS004G013082P05LogP3 : Rat := ((3657637275548729138264393500332307245767493943110940887031521 : Rat) / 31564518959354978974485655100675989606503237600187985934117808108412641)
def q11EdgeS004G013082P05LogP4 : Rat := ((563552239026449692494112690610949736655782074900253936266183818713229483702994561 : Rat) / 9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321)
def q11EdgeS004G013082P05LogP5 : Rat := ((86829584834674117484859460153015023648569391932311713056490724412319054848732857591618827687089607201 : Rat) / 3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401)
def q11EdgeS004G013082P05LogP6 : Rat := ((13378310439483529925290052611346727616873746919378885648781169806995456514316346838793582110007077115569946704399247573441 : Rat) / 996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881)
theorem q11EdgeS004G013082P05LogH6_exact : hsum (q11EdgeS004G013082P05LogY ^ 2) 6 0 = q11EdgeS004G013082P05LogH6 := by
  have hBridge1 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt2 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge6 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge8 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082P05LogH5_exact : hsum (q11EdgeS004G013082P05LogY ^ 2) 5 1 = q11EdgeS004G013082P05LogH5 := by
  have hBridge1 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt2 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge6 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge8 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154075485503658638241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 316033454502191198616481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH6)) = q11EdgeS004G013082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 5 0 q11EdgeS004G013082P05LogH6 q11EdgeS004G013082P05LogH5 q11EdgeS004G013082P05LogH6_exact hBridge32
theorem q11EdgeS004G013082P05LogH4_exact : hsum (q11EdgeS004G013082P05LogY ^ 2) 4 2 = q11EdgeS004G013082P05LogH4 := by
  have hBridge1 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt2 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge6 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge8 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogH4 = N3.frac (3477754678893636112525460) (31287311995716928663031619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3476367999524103184781291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154075485503658638241 : Int) * (1 : Int) * (3476367999524103184781291 : Int) = (154075485503658638241 : Int) * 316033454502191198616481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH5) = N3.frac (154075485503658638241) (3476367999524103184781291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3476367999524103184781291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31287311995716928663031619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3476367999524103184781291 + (154075485503658638241 : Int) * 9) * (31287311995716928663031619 : Int) = (3477754678893636112525460 : Int) * 9 * 3476367999524103184781291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH5)) = N3.frac (3477754678893636112525460) (31287311995716928663031619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31287311995716928663031619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31287311995716928663031619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3477754678893636112525460 : Int) * 31287311995716928663031619 = (3477754678893636112525460 : Int) * 31287311995716928663031619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH5)) = q11EdgeS004G013082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 4 1 q11EdgeS004G013082P05LogH5 q11EdgeS004G013082P05LogH4 q11EdgeS004G013082P05LogH5_exact hBridge32
theorem q11EdgeS004G013082P05LogH3_exact : hsum (q11EdgeS004G013082P05LogY ^ 2) 3 3 = q11EdgeS004G013082P05LogH3 := by
  have hBridge1 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt2 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge6 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge8 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogH3 = N3.frac (1099065349919839887366498254786091837354805813751) (7690540116073318687762734807852651855136411398797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P05LogH4 = N3.frac (3477754678893636112525460) (31287311995716928663031619) := rfl
  have hInt19 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31287311995716928663031619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1098648588010474098251819258264664550733773056971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154075485503658638241 : Int) * (3477754678893636112525460 : Int) * (1098648588010474098251819258264664550733773056971 : Int) = (59537415623684159239856645918183803004679540 : Int) * 316033454502191198616481 * 31287311995716928663031619 := rfl
  have hBridge23 : ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH4) = N3.frac (59537415623684159239856645918183803004679540) (1098648588010474098251819258264664550733773056971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1098648588010474098251819258264664550733773056971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7690540116073318687762734807852651855136411398797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1098648588010474098251819258264664550733773056971 + (59537415623684159239856645918183803004679540 : Int) * 7) * (7690540116073318687762734807852651855136411398797 : Int) = (1099065349919839887366498254786091837354805813751 : Int) * 7 * 1098648588010474098251819258264664550733773056971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH4)) = N3.frac (1099065349919839887366498254786091837354805813751) (7690540116073318687762734807852651855136411398797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7690540116073318687762734807852651855136411398797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7690540116073318687762734807852651855136411398797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1099065349919839887366498254786091837354805813751 : Int) * 7690540116073318687762734807852651855136411398797 = (1099065349919839887366498254786091837354805813751 : Int) * 7690540116073318687762734807852651855136411398797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH4)) = q11EdgeS004G013082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 3 2 q11EdgeS004G013082P05LogH4 q11EdgeS004G013082P05LogH3 q11EdgeS004G013082P05LogH4_exact hBridge32
theorem q11EdgeS004G013082P05LogH2_exact : hsum (q11EdgeS004G013082P05LogY ^ 2) 2 4 = q11EdgeS004G013082P05LogH2 := by
  have hBridge1 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt2 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge6 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge8 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogH2 = N3.frac (347330665001039874290232801327105589958525077100912839665257188144147616) (1736048542764523843596711030537179428357678068010339226376479445962695255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P05LogH3 = N3.frac (1099065349919839887366498254786091837354805813751) (7690540116073318687762734807852651855136411398797) := rfl
  have hInt19 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7690540116073318687762734807852651855136411398797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347209708552904768719342206107435885671535613602067845275295889192539051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154075485503658638241 : Int) * (1099065349919839887366498254786091837354805813751 : Int) * (347209708552904768719342206107435885671535613602067845275295889192539051 : Int) = (24191289627021114178119043933940857397892699768998877992259790321713 : Int) * 316033454502191198616481 * 7690540116073318687762734807852651855136411398797 := rfl
  have hBridge23 : ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH3) = N3.frac (24191289627021114178119043933940857397892699768998877992259790321713) (347209708552904768719342206107435885671535613602067845275295889192539051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347209708552904768719342206107435885671535613602067845275295889192539051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1736048542764523843596711030537179428357678068010339226376479445962695255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347209708552904768719342206107435885671535613602067845275295889192539051 + (24191289627021114178119043933940857397892699768998877992259790321713 : Int) * 5) * (1736048542764523843596711030537179428357678068010339226376479445962695255 : Int) = (347330665001039874290232801327105589958525077100912839665257188144147616 : Int) * 5 * 347209708552904768719342206107435885671535613602067845275295889192539051 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH3)) = N3.frac (347330665001039874290232801327105589958525077100912839665257188144147616) (1736048542764523843596711030537179428357678068010339226376479445962695255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1736048542764523843596711030537179428357678068010339226376479445962695255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1736048542764523843596711030537179428357678068010339226376479445962695255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347330665001039874290232801327105589958525077100912839665257188144147616 : Int) * 1736048542764523843596711030537179428357678068010339226376479445962695255 = (347330665001039874290232801327105589958525077100912839665257188144147616 : Int) * 1736048542764523843596711030537179428357678068010339226376479445962695255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH3)) = q11EdgeS004G013082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 2 3 q11EdgeS004G013082P05LogH3 q11EdgeS004G013082P05LogH2 q11EdgeS004G013082P05LogH3_exact hBridge32
theorem q11EdgeS004G013082P05LogH1_exact : hsum (q11EdgeS004G013082P05LogY ^ 2) 1 5 = q11EdgeS004G013082P05LogH1 := by
  have hBridge1 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt2 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge6 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge8 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogH1 = N3.frac (548809963575888509006203886682661683820874335478381391680401110288706929991760924378758563248023) (1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P05LogH2 = N3.frac (347330665001039874290232801327105589958525077100912839665257188144147616) (1736048542764523843596711030537179428357678068010339226376479445962695255) := rfl
  have hInt19 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1736048542764523843596711030537179428357678068010339226376479445962695255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (548649418153367477504535772627977655071247280737842846069254169193076285193241388743893823497655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154075485503658638241 : Int) * (347330665001039874290232801327105589958525077100912839665257188144147616 : Int) * (548649418153367477504535772627977655071247280737842846069254169193076285193241388743893823497655 : Int) = (53515140840343833889371351561342916542351580179515203715647031876881599506511878288246583456 : Int) * 316033454502191198616481 * 1736048542764523843596711030537179428357678068010339226376479445962695255 := rfl
  have hBridge23 : ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH2) = N3.frac (53515140840343833889371351561342916542351580179515203715647031876881599506511878288246583456) (548649418153367477504535772627977655071247280737842846069254169193076285193241388743893823497655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548649418153367477504535772627977655071247280737842846069254169193076285193241388743893823497655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 548649418153367477504535772627977655071247280737842846069254169193076285193241388743893823497655 + (53515140840343833889371351561342916542351580179515203715647031876881599506511878288246583456 : Int) * 3) * (1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965 : Int) = (548809963575888509006203886682661683820874335478381391680401110288706929991760924378758563248023 : Int) * 3 * 548649418153367477504535772627977655071247280737842846069254169193076285193241388743893823497655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH2)) = N3.frac (548809963575888509006203886682661683820874335478381391680401110288706929991760924378758563248023) (1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548809963575888509006203886682661683820874335478381391680401110288706929991760924378758563248023 : Int) * 1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965 = (548809963575888509006203886682661683820874335478381391680401110288706929991760924378758563248023 : Int) * 1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH2)) = q11EdgeS004G013082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 1 4 q11EdgeS004G013082P05LogH2 q11EdgeS004G013082P05LogH1 q11EdgeS004G013082P05LogH2_exact hBridge32
theorem q11EdgeS004G013082P05LogH0_exact : hsum (q11EdgeS004G013082P05LogY ^ 2) 0 6 = q11EdgeS004G013082P05LogH0 := by
  have hBridge1 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt2 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge6 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge8 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082P05LogH0 = N3.frac (173419756983488334648113171621411181574297988357597354526252322684146347836347358051105934197208863943644913489053001236) (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082P05LogH1 = N3.frac (548809963575888509006203886682661683820874335478381391680401110288706929991760924378758563248023) (1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965) := rfl
  have hInt19 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (154075485503658638241 : Int) * (548809963575888509006203886682661683820874335478381391680401110288706929991760924378758563248023 : Int) * (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 : Int) = (28186053862400078412927516385740217937669574980471329838386710363618760052672065716031859284194411962590644705149181 : Int) * 316033454502191198616481 * 1645948254460102432513607317883932965213741842213528538207762507579228855579724166231681470492965 := rfl
  have hBridge23 : ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH1) = N3.frac (28186053862400078412927516385740217937669574980471329838386710363618760052672065716031859284194411962590644705149181) (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 + (28186053862400078412927516385740217937669574980471329838386710363618760052672065716031859284194411962590644705149181 : Int) * 1) * (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 : Int) = (173419756983488334648113171621411181574297988357597354526252322684146347836347358051105934197208863943644913489053001236 : Int) * 1 * 173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH1)) = N3.frac (173419756983488334648113171621411181574297988357597354526252322684146347836347358051105934197208863943644913489053001236) (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173419756983488334648113171621411181574297988357597354526252322684146347836347358051105934197208863943644913489053001236 : Int) * 173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 = (173419756983488334648113171621411181574297988357597354526252322684146347836347358051105934197208863943644913489053001236 : Int) * 173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082P05LogY ^ 2) * q11EdgeS004G013082P05LogH1)) = q11EdgeS004G013082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 0 5 q11EdgeS004G013082P05LogH1 q11EdgeS004G013082P05LogH0 q11EdgeS004G013082P05LogH1_exact hBridge32
theorem q11EdgeS004G013082P05LogP0_exact : (q11EdgeS004G013082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P05LogP0 := by
  have hBridge1 : q11EdgeS004G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082P05LogP1_exact : (q11EdgeS004G013082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P05LogP1 := by
  have hBridge1 : q11EdgeS004G013082P05LogP1 = N3.frac (154075485503658638241) (316033454502191198616481) := rfl
  have hBridge2 : q11EdgeS004G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt4 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge8 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge10 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (154075485503658638241 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 1 * 316033454502191198616481 := rfl
  have hBridge15 : (q11EdgeS004G013082P05LogP0 * (q11EdgeS004G013082P05LogY ^ 2)) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154075485503658638241 : Int) * 316033454502191198616481 = (154075485503658638241 : Int) * 316033454502191198616481 := rfl
  have hBridge19 : (q11EdgeS004G013082P05LogP0 * (q11EdgeS004G013082P05LogY ^ 2)) = q11EdgeS004G013082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 0 q11EdgeS004G013082P05LogP0 q11EdgeS004G013082P05LogP1 q11EdgeS004G013082P05LogP0_exact hBridge19
theorem q11EdgeS004G013082P05LogP2_exact : (q11EdgeS004G013082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P05LogP2 := by
  have hBridge1 : q11EdgeS004G013082P05LogP2 = N3.frac (23739255233188123176515267644778507574081) (99877144364588554386529023478605868248524823361) := rfl
  have hBridge2 : q11EdgeS004G013082P05LogP1 = N3.frac (154075485503658638241) (316033454502191198616481) := rfl
  have hBridge3 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt4 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge8 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge10 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge9.trans hBridge8
  have hInt11 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (99877144364588554386529023478605868248524823361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154075485503658638241 : Int) * (154075485503658638241 : Int) * (99877144364588554386529023478605868248524823361 : Int) = (23739255233188123176515267644778507574081 : Int) * 316033454502191198616481 * 316033454502191198616481 := rfl
  have hBridge15 : (q11EdgeS004G013082P05LogP1 * (q11EdgeS004G013082P05LogY ^ 2)) = N3.frac (23739255233188123176515267644778507574081) (99877144364588554386529023478605868248524823361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99877144364588554386529023478605868248524823361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (99877144364588554386529023478605868248524823361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23739255233188123176515267644778507574081 : Int) * 99877144364588554386529023478605868248524823361 = (23739255233188123176515267644778507574081 : Int) * 99877144364588554386529023478605868248524823361 := rfl
  have hBridge19 : (q11EdgeS004G013082P05LogP1 * (q11EdgeS004G013082P05LogY ^ 2)) = q11EdgeS004G013082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 1 q11EdgeS004G013082P05LogP1 q11EdgeS004G013082P05LogP2 q11EdgeS004G013082P05LogP1_exact hBridge19
theorem q11EdgeS004G013082P05LogP3_exact : (q11EdgeS004G013082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P05LogP3 := by
  have hBridge1 : q11EdgeS004G013082P05LogP3 = N3.frac (3657637275548729138264393500332307245767493943110940887031521) (31564518959354978974485655100675989606503237600187985934117808108412641) := rfl
  have hBridge2 : q11EdgeS004G013082P05LogP2 = N3.frac (23739255233188123176515267644778507574081) (99877144364588554386529023478605868248524823361) := rfl
  have hBridge3 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt4 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge8 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge10 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge9.trans hBridge8
  have hInt11 : (99877144364588554386529023478605868248524823361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31564518959354978974485655100675989606503237600187985934117808108412641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23739255233188123176515267644778507574081 : Int) * (154075485503658638241 : Int) * (31564518959354978974485655100675989606503237600187985934117808108412641 : Int) = (3657637275548729138264393500332307245767493943110940887031521 : Int) * 99877144364588554386529023478605868248524823361 * 316033454502191198616481 := rfl
  have hBridge15 : (q11EdgeS004G013082P05LogP2 * (q11EdgeS004G013082P05LogY ^ 2)) = N3.frac (3657637275548729138264393500332307245767493943110940887031521) (31564518959354978974485655100675989606503237600187985934117808108412641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31564518959354978974485655100675989606503237600187985934117808108412641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31564518959354978974485655100675989606503237600187985934117808108412641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3657637275548729138264393500332307245767493943110940887031521 : Int) * 31564518959354978974485655100675989606503237600187985934117808108412641 = (3657637275548729138264393500332307245767493943110940887031521 : Int) * 31564518959354978974485655100675989606503237600187985934117808108412641 := rfl
  have hBridge19 : (q11EdgeS004G013082P05LogP2 * (q11EdgeS004G013082P05LogY ^ 2)) = q11EdgeS004G013082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 2 q11EdgeS004G013082P05LogP2 q11EdgeS004G013082P05LogP3 q11EdgeS004G013082P05LogP2_exact hBridge19
theorem q11EdgeS004G013082P05LogP4_exact : (q11EdgeS004G013082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P05LogP4 := by
  have hBridge1 : q11EdgeS004G013082P05LogP4 = N3.frac (563552239026449692494112690610949736655782074900253936266183818713229483702994561) (9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321) := rfl
  have hBridge2 : q11EdgeS004G013082P05LogP3 = N3.frac (3657637275548729138264393500332307245767493943110940887031521) (31564518959354978974485655100675989606503237600187985934117808108412641) := rfl
  have hBridge3 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt4 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge8 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge10 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge9.trans hBridge8
  have hInt11 : (31564518959354978974485655100675989606503237600187985934117808108412641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3657637275548729138264393500332307245767493943110940887031521 : Int) * (154075485503658638241 : Int) * (9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321 : Int) = (563552239026449692494112690610949736655782074900253936266183818713229483702994561 : Int) * 31564518959354978974485655100675989606503237600187985934117808108412641 * 316033454502191198616481 := rfl
  have hBridge15 : (q11EdgeS004G013082P05LogP3 * (q11EdgeS004G013082P05LogY ^ 2)) = N3.frac (563552239026449692494112690610949736655782074900253936266183818713229483702994561) (9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (563552239026449692494112690610949736655782074900253936266183818713229483702994561 : Int) * 9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321 = (563552239026449692494112690610949736655782074900253936266183818713229483702994561 : Int) * 9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321 := rfl
  have hBridge19 : (q11EdgeS004G013082P05LogP3 * (q11EdgeS004G013082P05LogY ^ 2)) = q11EdgeS004G013082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 3 q11EdgeS004G013082P05LogP3 q11EdgeS004G013082P05LogP4 q11EdgeS004G013082P05LogP3_exact hBridge19
theorem q11EdgeS004G013082P05LogP5_exact : (q11EdgeS004G013082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P05LogP5 := by
  have hBridge1 : q11EdgeS004G013082P05LogP5 = N3.frac (86829584834674117484859460153015023648569391932311713056490724412319054848732857591618827687089607201) (3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401) := rfl
  have hBridge2 : q11EdgeS004G013082P05LogP4 = N3.frac (563552239026449692494112690610949736655782074900253936266183818713229483702994561) (9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321) := rfl
  have hBridge3 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt4 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge8 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge10 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge9.trans hBridge8
  have hInt11 : (9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (563552239026449692494112690610949736655782074900253936266183818713229483702994561 : Int) * (154075485503658638241 : Int) * (3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401 : Int) = (86829584834674117484859460153015023648569391932311713056490724412319054848732857591618827687089607201 : Int) * 9975443966424863227355195865963230092204496013415324473986439439874114276240752522616251336321 * 316033454502191198616481 := rfl
  have hBridge15 : (q11EdgeS004G013082P05LogP4 * (q11EdgeS004G013082P05LogY ^ 2)) = N3.frac (86829584834674117484859460153015023648569391932311713056490724412319054848732857591618827687089607201) (3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86829584834674117484859460153015023648569391932311713056490724412319054848732857591618827687089607201 : Int) * 3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401 = (86829584834674117484859460153015023648569391932311713056490724412319054848732857591618827687089607201 : Int) * 3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401 := rfl
  have hBridge19 : (q11EdgeS004G013082P05LogP4 * (q11EdgeS004G013082P05LogY ^ 2)) = q11EdgeS004G013082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 4 q11EdgeS004G013082P05LogP4 q11EdgeS004G013082P05LogP5 q11EdgeS004G013082P05LogP4_exact hBridge19
theorem q11EdgeS004G013082P05LogP6_exact : (q11EdgeS004G013082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P05LogP6 := by
  have hBridge1 : q11EdgeS004G013082P05LogP6 = N3.frac (13378310439483529925290052611346727616873746919378885648781169806995456514316346838793582110007077115569946704399247573441) (996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881) := rfl
  have hBridge2 : q11EdgeS004G013082P05LogP5 = N3.frac (86829584834674117484859460153015023648569391932311713056490724412319054848732857591618827687089607201) (3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401) := rfl
  have hBridge3 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hInt4 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge8 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge10 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge9.trans hBridge8
  have hInt11 : (3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86829584834674117484859460153015023648569391932311713056490724412319054848732857591618827687089607201 : Int) * (154075485503658638241 : Int) * (996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881 : Int) = (13378310439483529925290052611346727616873746919378885648781169806995456514316346838793582110007077115569946704399247573441 : Int) * 3152574016902289719449095347364098933752005796047579694480253381341504165023539745188907315234993991485133142624506401 * 316033454502191198616481 := rfl
  have hBridge15 : (q11EdgeS004G013082P05LogP5 * (q11EdgeS004G013082P05LogY ^ 2)) = N3.frac (13378310439483529925290052611346727616873746919378885648781169806995456514316346838793582110007077115569946704399247573441) (996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13378310439483529925290052611346727616873746919378885648781169806995456514316346838793582110007077115569946704399247573441 : Int) * 996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881 = (13378310439483529925290052611346727616873746919378885648781169806995456514316346838793582110007077115569946704399247573441 : Int) * 996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881 := rfl
  have hBridge19 : (q11EdgeS004G013082P05LogP5 * (q11EdgeS004G013082P05LogY ^ 2)) = q11EdgeS004G013082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05LogY ^ 2) 5 q11EdgeS004G013082P05LogP5 q11EdgeS004G013082P05LogP6 q11EdgeS004G013082P05LogP5_exact hBridge19
def q11EdgeS004G013082P05LogPositive : QI := ⟨((810685842441 : Rat) / 1099511627776), ((810685842443 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P05LogPositive_exact : logPos q11EdgeS004G013082P05LogArgument q11EdgeS004G013082P05LogK = q11EdgeS004G013082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082P05LogArgument q11EdgeS004G013082P05LogK q11EdgeS004G013082P05LogDown q11EdgeS004G013082P05LogUp q11EdgeS004G013082P05LogY q11EdgeS004G013082P05LogH0 q11EdgeS004G013082P05LogP6 q11EdgeS004G013082P05LogPositive
    q11EdgeS004G013082P05LogDown_exact q11EdgeS004G013082P05LogUp_exact q11EdgeS004G013082P05LogY_exact q11EdgeS004G013082P05LogH0_exact q11EdgeS004G013082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P05LogDown = N3.frac (287290621615) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G013082P05LogUp = N3.frac (1149162486461) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082P05LogY = N3.frac (12412714671) (562168528559) := rfl
  have hBridge7 : q11EdgeS004G013082P05LogH0 = N3.frac (173419756983488334648113171621411181574297988357597354526252322684146347836347358051105934197208863943644913489053001236) (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055) := rfl
  have hBridge8 : q11EdgeS004G013082P05LogP6 = N3.frac (13378310439483529925290052611346727616873746919378885648781169806995456514316346838793582110007077115569946704399247573441) (996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (287290621615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287290621614 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (562168528559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562168528558 rfl
  have hInt15 : (0 : Int) * 562168528559 ≤ (12412714671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12412714671 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G013082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12412714671 : Int) * (173419756983488334648113171621411181574297988357597354526252322684146347836347358051105934197208863943644913489053001236 : Int) * (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 : Int) = (2152609961750200356243991987853431431250733516612135876838800460429329470899297958333052597184855072724524134880093986338678333356 : Int) * 562168528559 * 173391570929625934569700244105025441356360318782616883196413935973782729076294685985389902337924669531682322844347852055 := rfl
  have hBridge21 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0) = N3.frac (2152609961750200356243991987853431431250733516612135876838800460429329470899297958333052597184855072724524134880093986338678333356) (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2152609961750200356243991987853431431250733516612135876838800460429329470899297958333052597184855072724524134880093986338678333356 : Int) * (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 : Int) = (4305219923500400712487983975706862862501467033224271753677600920858658941798595916666105194369710145449048269760187972677356666712 : Int) * 1 * 97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) = N3.frac (4305219923500400712487983975706862862501467033224271753677600920858658941798595916666105194369710145449048269760187972677356666712) (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (560099105891437287049199910953020630525806343937417850466476067159100484233702279122735609583719654985041834585210087169198050491412321772992371389706479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12412714671 : Int) * (13378310439483529925290052611346727616873746919378885648781169806995456514316346838793582110007077115569946704399247573441 : Int) * (560099105891437287049199910953020630525806343937417850466476067159100484233702279122735609583719654985041834585210087169198050491412321772992371389706479 : Int) = (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911 : Int) * 562168528559 * 996318857135479924821523685469971542676064305722745659585307207825255125380097165516283213314490879400921271423602525901991152575156728594881 := rfl
  have hBridge31 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) = N3.frac (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911) (560099105891437287049199910953020630525806343937417850466476067159100484233702279122735609583719654985041834585210087169198050491412321772992371389706479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (562168528559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12412714671 : Int) * (12412714671 : Int) * (316033454502191198616481 : Int) = (154075485503658638241 : Int) * 562168528559 * 562168528559 := rfl
  have hBridge36 : (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) = N3.frac (154075485503658638241) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G013082P05LogY ^ 2) = (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogY) := pow_two q11EdgeS004G013082P05LogY
  have hBridge38 : (q11EdgeS004G013082P05LogY ^ 2) = N3.frac (154075485503658638241) (316033454502191198616481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 316033454502191198616481 - (154075485503658638241 : Int) * 1) * (316033454502191198616481 : Int) = (315879379016687539978240 : Int) * 1 * 316033454502191198616481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2)) = N3.frac (315879379016687539978240) (316033454502191198616481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (560099105891437287049199910953020630525806343937417850466476067159100484233702279122735609583719654985041834585210087169198050491412321772992371389706479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (316033454502191198616481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (559826041314124349530496635247226862089829739933421121499813342850987778451777785257142336819559608744360122495145141899395732530380046900022852357980160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (315879379016687539978240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911 : Int) * 316033454502191198616481 * (559826041314124349530496635247226862089829739933421121499813342850987778451777785257142336819559608744360122495145141899395732530380046900022852357980160 : Int) = (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911 : Int) * 560099105891437287049199910953020630525806343937417850466476067159100484233702279122735609583719654985041834585210087169198050491412321772992371389706479 * (315879379016687539978240 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))) = N3.frac (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911) (559826041314124349530496635247226862089829739933421121499813342850987778451777785257142336819559608744360122495145141899395732530380046900022852357980160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (559826041314124349530496635247226862089829739933421121499813342850987778451777785257142336819559608744360122495145141899395732530380046900022852357980160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911 : Int) * (279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080 : Int) = (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911 : Int) * 1 * 559826041314124349530496635247226862089829739933421121499813342850987778451777785257142336819559608744360122495145141899395732530380046900022852357980160 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2)))) = N3.frac (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911) (279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G013082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G013082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G013082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1149162486461 : Int) * 274877906944 - (287290621615 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G013082P05LogUp - q11EdgeS004G013082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1149162486460 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (287290621615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1149162486460 : Int) = (1 : Int) * 1099511627776 * (287290621615 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G013082P05LogUp - q11EdgeS004G013082P05LogDown) / q11EdgeS004G013082P05LogDown) = N3.frac (1) (1149162486460) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4305219923500400712487983975706862862501467033224271753677600920858658941798595916666105194369710145449048269760187972677356666712 : Int) * 279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080 - (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911 : Int) * 97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745) * (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) = (135993019596557761288212348804934727600303787332726693200114192749856560412795041885766056031022751268953097485824649590828604969580482756698053984052667 : Int) * 97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 * 279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) = N3.frac (135993019596557761288212348804934727600303787332726693200114192749856560412795041885766056031022751268953097485824649590828604969580482756698053984052667) (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G013082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((135993019596557761288212348804934727600303787332726693200114192749856560412795041885766056031022751268953097485824649590828604969580482756698053984052667 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880) * (293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 : Int) = (216505351197397413503811400300739200037460806091079746077305827393147435914607335176822256227155949797990534681303785803270526737894857293519202010388258047437572295371 : Int) * 3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) + ((q11EdgeS004G013082P05LogK : Rat) * L2.lo)) = N3.frac (216505351197397413503811400300739200037460806091079746077305827393147435914607335176822256227155949797990534681303785803270526737894857293519202010388258047437572295371) (293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4305219923500400712487983975706862862501467033224271753677600920858658941798595916666105194369710145449048269760187972677356666712 : Int) * 279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080 + (166061150265369669566515369979225386957809625540915348100257379731834741505597039941017568597527982026263439984384640596212250652911 : Int) * 97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745) * (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) = (135993019596557761291865694110772860330767125472269651713186004511756698071000704239866420344145886147655483994970265195406400649236944849814723498416709 : Int) * 97475284294041291377333597054225266224564625565839903413958794971863073605987928868277600369207825452412191065238223579711574338745 * 279913020657062174765248317623613431044914869966710560749906671425493889225888892628571168409779804372180061247572570949697866265190023450011426178990080 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) = N3.frac (135993019596557761291865694110772860330767125472269651713186004511756698071000704239866420344145886147655483994970265195406400649236944849814723498416709) (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1149162486460 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((135993019596557761291865694110772860330767125472269651713186004511756698071000704239866420344145886147655483994970265195406400649236944849814723498416709 : Int) * 1149162486460 + (1 : Int) * 3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880) * (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) = (135993019599237141504417436793264089738958737997398601848506118943339109426493319544364077587410056294440156863740740491002570714670527319559252142791237 : Int) * 3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 * 1149162486460 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) + ((q11EdgeS004G013082P05LogUp - q11EdgeS004G013082P05LogDown) / q11EdgeS004G013082P05LogDown)) = N3.frac (135993019599237141504417436793264089738958737997398601848506118943339109426493319544364077587410056294440156863740740491002570714670527319559252142791237) (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G013082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((135993019599237141504417436793264089738958737997398601848506118943339109426493319544364077587410056294440156863740740491002570714670527319559252142791237 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880) * (293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 : Int) = (216505351197652939113713222506812679314220209525693131887193330994518854408063913531112117366250501155679566494965710999752989279361889043560007320414013000626480461109 : Int) * 3079043227227683922417731493859747741494063569633816168248973385680432781484777818914282852507577848093980673723298280446676528917090257950125687968890880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) + ((q11EdgeS004G013082P05LogUp - q11EdgeS004G013082P05LogDown) / q11EdgeS004G013082P05LogDown)) + ((q11EdgeS004G013082P05LogK : Rat) * L2.hi)) = N3.frac (216505351197652939113713222506812679314220209525693131887193330994518854408063913531112117366250501155679566494965710999752989279361889043560007320414013000626480461109) (293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (810685842441 : Int) * 293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 ≤ (216505351197397413503811400300739200037460806091079746077305827393147435914607335176822256227155949797990534681303785803270526737894857293519202010388258047437572295371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194751327737574253560163416375199615547567465224362151679877416969482187274630874931702664135585571286016841763273234572507290511133649760080437287216540225048879824896 rfl
  have hInt114 : (216505351197397413503811400300739200037460806091079746077305827393147435914607335176822256227155949797990534681303785803270526737894857293519202010388258047437572295371 : Int) * 1099511627776 < ((810685842441 : Int)+1) * 293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98889116753591281643553957840856039120674376056938981308954425994731449265284001902621490957376488506881400588573296384397743450838611473261322200783459774951120175103 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) + ((q11EdgeS004G013082P05LogK : Rat) * L2.lo))) = N3.frac (810685842441) 1099511627776 := root129_rdn_cert (810685842441 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((810685842443 : Int)-1) * 293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 < (216505351197652939113713222506812679314220209525693131887193330994518854408063913531112117366250501155679566494965710999752989279361889043560007320414013000626480461109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182064262528016435704840555212678837585774637011170178875996147707820621835248451676234223107721694553991487549807722020964235075601189375060838863247639563815652163583 rfl
  have hInt118 : (216505351197652939113713222506812679314220209525693131887193330994518854408063913531112117366250501155679566494965710999752989279361889043560007320414013000626480461109 : Int) * 1099511627776 ≤ (810685842443 : Int) * 293640444491165535203717374216055654668241841281301132988831842964213636539914876834324155092962059792898242351846530956905033961972261233341759488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111576181963149099498876819003376817082467204270130954112835695256393014704666425158089931985240365238906754802038808935940798886371071858280920624752360436184347836416 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) + ((q11EdgeS004G013082P05LogUp - q11EdgeS004G013082P05LogDown) / q11EdgeS004G013082P05LogDown)) + ((q11EdgeS004G013082P05LogK : Rat) * L2.hi))) = N3.frac (810685842443) 1099511627776 := root129_rup_cert (810685842443 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G013082P05LogPositive.lo = N3.frac (810685842441) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G013082P05LogPositive.hi = N3.frac (810685842443) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (810685842441 : Int) * 1099511627776 = (810685842441 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) + ((q11EdgeS004G013082P05LogK : Rat) * L2.lo))) = q11EdgeS004G013082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (810685842443 : Int) * 1099511627776 = (810685842443 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082P05LogY * q11EdgeS004G013082P05LogP6) / ((1 : Rat) - (q11EdgeS004G013082P05LogY ^ 2))))) + ((q11EdgeS004G013082P05LogUp - q11EdgeS004G013082P05LogDown) / q11EdgeS004G013082P05LogDown)) + ((q11EdgeS004G013082P05LogK : Rat) * L2.hi))) = q11EdgeS004G013082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G013082P05LogValue : QI := ⟨((810685842441 : Rat) / 1099511627776), ((810685842443 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G013082P05LogValue_exact : logI q11EdgeS004G013082P05LogArgument = q11EdgeS004G013082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082P05LogArgument q11EdgeS004G013082P05LogK q11EdgeS004G013082P05LogPositive q11EdgeS004G013082P05LogValue q11EdgeS004G013082P05LogK_exact q11EdgeS004G013082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P05LogArgument = N3.frac (16271363629481432691497999993071498163532569) (7784170524696273616771143988759402506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7784170524696273616771143988759402506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7784170524696273616771143988759402506249999 rfl
  have hInt7 : (0 : Int) * 7784170524696273616771143988759402506250000 < (16271363629481432691497999993071498163532569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16271363629481432691497999993071498163532568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P05LogPositive.lo = N3.frac (810685842441) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G013082P05LogPositive.hi = N3.frac (810685842443) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G013082P05LogValue.lo = N3.frac (810685842441) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G013082P05LogValue.hi = N3.frac (810685842443) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (810685842441 : Int) * 1099511627776 = (810685842441 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G013082P05LogPositive.lo = q11EdgeS004G013082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810685842443 : Int) * 1099511627776 = (810685842443 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G013082P05LogPositive.hi = q11EdgeS004G013082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082P05AtanMagnitude : Rat := ((3531179042696262568837 : Rat) / 1949907228025000000000)
def q11EdgeS004G013082P05AtanReduced : Rat := ((1949907228025000000000 : Rat) / 3531179042696262568837)
def q11EdgeS004G013082P05AtanRatio : Rat := ((368635413353737431163 : Rat) / 9012265313417525137674)
def q11EdgeS004G013082P05AtanDown : Rat := ((44974144601 : Rat) / 1099511627776)
def q11EdgeS004G013082P05AtanUp : Rat := ((22487072301 : Rat) / 549755813888)
def q11EdgeS004G013082P05AtanIndex : Nat := 2
theorem q11EdgeS004G013082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082P05AtanArgument = q11EdgeS004G013082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082P05AtanArgument = N3.frac (3531179042696262568837) (1949907228025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1949907228025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949907228024999999999 rfl
  have hInt5 : (0 : Int) * 1949907228025000000000 ≤ (3531179042696262568837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3531179042696262568837 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082P05AtanMagnitude = N3.frac (3531179042696262568837) (1949907228025000000000) := rfl
  have hInt8 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3531179042696262568837 : Int) * 1949907228025000000000 = (3531179042696262568837 : Int) * 1949907228025000000000 := rfl
  have hBridge11 : q11EdgeS004G013082P05AtanArgument = q11EdgeS004G013082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082P05AtanMagnitude = q11EdgeS004G013082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G013082P05AtanMagnitude = N3.frac (3531179042696262568837) (1949907228025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1949907228025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949907228024999999999 rfl
  have hInt5 : (1 : Int) * 1949907228025000000000 < (3531179042696262568837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581271814671262568836 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1949907228025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1949907228025000000000 * (3531179042696262568837 : Int) = (1949907228025000000000 : Int) * 1 * (3531179042696262568837 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082P05AtanMagnitude) = N3.frac (1949907228025000000000) (3531179042696262568837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082P05AtanReduced = N3.frac (1949907228025000000000) (3531179042696262568837) := rfl
  have hInt14 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1949907228025000000000 : Int) * 3531179042696262568837 = (1949907228025000000000 : Int) * 3531179042696262568837 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082P05AtanMagnitude) = q11EdgeS004G013082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082P05AtanIndex_exact : atIdx q11EdgeS004G013082P05AtanReduced = q11EdgeS004G013082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G013082P05AtanReduced = N3.frac (1949907228025000000000) (3531179042696262568837) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3531179042696262568837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3531179042696262568836 rfl
  have hInt12 : (1 : Int) * 3531179042696262568837 ≤ (1949907228025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12068078781503737431163 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3531179042696262568837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3531179042696262568836 rfl
  have hInt24 : (3 : Int) * 3531179042696262568837 ≤ (1949907228025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5005720696111212293489 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3531179042696262568837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3531179042696262568836 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1949907228025000000000 : Int) * 8 < (5 : Int) * 3531179042696262568837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2056637389281312844184 rfl
  have hBridge37 : q11EdgeS004G013082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G013082P05AtanIndex]
theorem q11EdgeS004G013082P05AtanRatio_exact : (q11EdgeS004G013082P05AtanReduced - (q11EdgeS004G013082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082P05AtanReduced * ((q11EdgeS004G013082P05AtanIndex : Rat) / 4)) = q11EdgeS004G013082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G013082P05AtanReduced = N3.frac (1949907228025000000000) (3531179042696262568837) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G013082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G013082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7062358085392525137674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1949907228025000000000 : Int) * 2 - (1 : Int) * 3531179042696262568837) * (7062358085392525137674 : Int) = (368635413353737431163 : Int) * 3531179042696262568837 * 2 := rfl
  have hBridge16 : (q11EdgeS004G013082P05AtanReduced - ((q11EdgeS004G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (368635413353737431163) (7062358085392525137674) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1949907228025000000000 : Int) * (1 : Int) * (3531179042696262568837 : Int) = (974953614012500000000 : Int) * 3531179042696262568837 * 2 := rfl
  have hBridge22 : (q11EdgeS004G013082P05AtanReduced * ((q11EdgeS004G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (974953614012500000000) (3531179042696262568837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3531179042696262568837 + (974953614012500000000 : Int) * 1) * (3531179042696262568837 : Int) = (4506132656708762568837 : Int) * 1 * 3531179042696262568837 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082P05AtanReduced * ((q11EdgeS004G013082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4506132656708762568837) (3531179042696262568837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7062358085392525137674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3531179042696262568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9012265313417525137674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4506132656708762568837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (368635413353737431163 : Int) * 3531179042696262568837 * (9012265313417525137674 : Int) = (368635413353737431163 : Int) * 7062358085392525137674 * (4506132656708762568837 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P05AtanReduced - ((q11EdgeS004G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P05AtanReduced * ((q11EdgeS004G013082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (368635413353737431163) (9012265313417525137674) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082P05AtanRatio = N3.frac (368635413353737431163) (9012265313417525137674) := rfl
  have hInt35 : (9012265313417525137674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9012265313417525137674 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (368635413353737431163 : Int) * 9012265313417525137674 = (368635413353737431163 : Int) * 9012265313417525137674 := rfl
  have hBridge38 : ((q11EdgeS004G013082P05AtanReduced - ((q11EdgeS004G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082P05AtanReduced * ((q11EdgeS004G013082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082P05AtanDown_exact : rdn q11EdgeS004G013082P05AtanRatio = q11EdgeS004G013082P05AtanDown := by
  have hBridge1 : q11EdgeS004G013082P05AtanRatio = N3.frac (368635413353737431163) (9012265313417525137674) := rfl
  have hInt2 : 0 < (9012265313417525137674 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44974144601 : Int) * 9012265313417525137674 ≤ (368635413353737431163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4230089202027969985414 rfl
  have hInt4 : (368635413353737431163 : Int) * 1099511627776 < ((44974144601 : Int)+1) * 9012265313417525137674 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4782176111389555152259 rfl
  have hBridge5 : (rdn q11EdgeS004G013082P05AtanRatio) = N3.frac (44974144601) 1099511627776 := root129_rdn_cert (44974144601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44974144601 : Int) * 1099511627776 = (44974144601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082P05AtanRatio) = q11EdgeS004G013082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082P05AtanUp_exact : rup q11EdgeS004G013082P05AtanRatio = q11EdgeS004G013082P05AtanUp := by
  have hBridge1 : q11EdgeS004G013082P05AtanRatio = N3.frac (368635413353737431163) (9012265313417525137674) := rfl
  have hInt2 : 0 < (9012265313417525137674 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44974144602 : Int)-1) * 9012265313417525137674 < (368635413353737431163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4230089202027969985413 rfl
  have hInt4 : (368635413353737431163 : Int) * 1099511627776 ≤ (44974144602 : Int) * 9012265313417525137674 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4782176111389555152260 rfl
  have hBridge5 : (rup q11EdgeS004G013082P05AtanRatio) = N3.frac (44974144602) 1099511627776 := root129_rup_cert (44974144602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082P05AtanUp = N3.frac (22487072301) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44974144602 : Int) * 549755813888 = (22487072301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082P05AtanRatio) = q11EdgeS004G013082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082P05AtanH0 : Rat := ((8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G013082P05AtanH1 : Rat := ((2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G013082P05AtanH2 : Rat := ((1222963627737459701891955354834595082241360977166908958533420445477184795093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G013082P05AtanH3 : Rat := ((144500634634070857979573294398856954866249526339935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G013082P05AtanH4 : Rat := ((13279979952617596004725127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G013082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082P05AtanP1 : Rat := ((2022673682591657449201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G013082P05AtanP2 : Rat := ((4091208826248897026866287793359033895538401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G013082P05AtanP3 : Rat := ((8275180422840348976057526880720592839770229905266430630202267601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G013082P05AtanP4 : Rat := ((16737989659976877702222981214075964908124523100842721566476065236223465441493665636801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G013082P05AtanP5 : Rat := ((33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G013082P05AtanP6 : Rat := ((68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G013082P05AtanH6_exact : hsum (-q11EdgeS004G013082P05AtanDown ^ 2) 6 0 = q11EdgeS004G013082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge8 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (-2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082P05AtanH5_exact : hsum (-q11EdgeS004G013082P05AtanDown ^ 2) 5 1 = q11EdgeS004G013082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge8 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (-2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2022673682591657449201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH6)) = q11EdgeS004G013082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P05AtanDown ^ 2) 5 0 q11EdgeS004G013082P05AtanH6 q11EdgeS004G013082P05AtanH5 q11EdgeS004G013082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_28bf5d474e32aef0 : q11EdgeS004G013082P05AtanH4 = N3.frac (13279979952617596004725127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanH4_exact : hsum (-q11EdgeS004G013082P05AtanDown ^ 2) 4 2 = q11EdgeS004G013082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge8 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (-2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P05AtanH4 = N3.frac (13279979952617596004725127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28bf5d474e32aef0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2022673682591657449201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2022673682591657449201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH5) = N3.frac (-2022673682591657449201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2022673682591657449201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279979952617596004725127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH5)) = N3.frac (13279979952617596004725127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279979952617596004725127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279979952617596004725127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH5)) = q11EdgeS004G013082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P05AtanDown ^ 2) 4 1 q11EdgeS004G013082P05AtanH5 q11EdgeS004G013082P05AtanH4 q11EdgeS004G013082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_769345ea00c5e768 : q11EdgeS004G013082P05AtanH3 = N3.frac (144500634634070857979573294398856954866249526339935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanH3_exact : hsum (-q11EdgeS004G013082P05AtanDown ^ 2) 3 3 = q11EdgeS004G013082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge8 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (-2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P05AtanH3 = N3.frac (144500634634070857979573294398856954866249526339935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_769345ea00c5e768
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P05AtanH4 = N3.frac (13279979952617596004725127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_28bf5d474e32aef0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2022673682591657449201 : Int) * (13279979952617596004725127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-26861065955504417513072005722152011383970773527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH4) = N3.frac (-26861065955504417513072005722152011383970773527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-26861065955504417513072005722152011383970773527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144500634634070857979573294398856954866249526339935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH4)) = N3.frac (144500634634070857979573294398856954866249526339935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144500634634070857979573294398856954866249526339935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144500634634070857979573294398856954866249526339935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH4)) = q11EdgeS004G013082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P05AtanDown ^ 2) 3 2 q11EdgeS004G013082P05AtanH4 q11EdgeS004G013082P05AtanH3 q11EdgeS004G013082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_34f2fcc6a08b9ee6 : q11EdgeS004G013082P05AtanH2 = N3.frac (1222963627737459701891955354834595082241360977166908958533420445477184795093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanH2_exact : hsum (-q11EdgeS004G013082P05AtanDown ^ 2) 2 4 = q11EdgeS004G013082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge8 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (-2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P05AtanH2 = N3.frac (1222963627737459701891955354834595082241360977166908958533420445477184795093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34f2fcc6a08b9ee6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P05AtanH3 = N3.frac (144500634634070857979573294398856954866249526339935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_769345ea00c5e768
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2022673682591657449201 : Int) * (144500634634070857979573294398856954866249526339935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-292277630792127701853962636049489845417072673578995888970530403720141935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH3) = N3.frac (-292277630792127701853962636049489845417072673578995888970530403720141935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-292277630792127701853962636049489845417072673578995888970530403720141935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222963627737459701891955354834595082241360977166908958533420445477184795093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH3)) = N3.frac (1222963627737459701891955354834595082241360977166908958533420445477184795093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222963627737459701891955354834595082241360977166908958533420445477184795093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222963627737459701891955354834595082241360977166908958533420445477184795093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH3)) = q11EdgeS004G013082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P05AtanDown ^ 2) 2 3 q11EdgeS004G013082P05AtanH3 q11EdgeS004G013082P05AtanH2 q11EdgeS004G013082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe4c4617ff764963 : q11EdgeS004G013082P05AtanH1 = N3.frac (2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanH1_exact : hsum (-q11EdgeS004G013082P05AtanDown ^ 2) 1 5 = q11EdgeS004G013082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge8 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (-2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P05AtanH1 = N3.frac (2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe4c4617ff764963
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P05AtanH2 = N3.frac (1222963627737459701891955354834595082241360977166908958533420445477184795093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34f2fcc6a08b9ee6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2022673682591657449201 : Int) * (1222963627737459701891955354834595082241360977166908958533420445477184795093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2473656344591380485005170441879831114919835790005932121284813010539096639165866095533226241570693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH2) = N3.frac (-2473656344591380485005170441879831114919835790005932121284813010539096639165866095533226241570693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2473656344591380485005170441879831114919835790005932121284813010539096639165866095533226241570693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH2)) = N3.frac (2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH2)) = q11EdgeS004G013082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P05AtanDown ^ 2) 1 4 q11EdgeS004G013082P05AtanH2 q11EdgeS004G013082P05AtanH1 q11EdgeS004G013082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c2586541d857e04b : q11EdgeS004G013082P05AtanH0 = N3.frac (8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanH0_exact : hsum (-q11EdgeS004G013082P05AtanDown ^ 2) 0 6 = q11EdgeS004G013082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge8 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (-2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082P05AtanH0 = N3.frac (8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2586541d857e04b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082P05AtanH1 = N3.frac (2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe4c4617ff764963
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2022673682591657449201 : Int) * (2464591370144059764681244900183952861251203887531928017167548244024124686637473969180987984170174587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4985064102732904078038099206872600079669435099688031500430759435735808107842535976025164788762904984289275796847253654987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH1) = N3.frac (-4985064102732904078038099206872600079669435099688031500430759435735808107842535976025164788762904984289275796847253654987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4985064102732904078038099206872600079669435099688031500430759435735808107842535976025164788762904984289275796847253654987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH1)) = N3.frac (8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082P05AtanDown ^ 2)) * q11EdgeS004G013082P05AtanH1)) = q11EdgeS004G013082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082P05AtanDown ^ 2) 0 5 q11EdgeS004G013082P05AtanH1 q11EdgeS004G013082P05AtanH0 q11EdgeS004G013082P05AtanH1_exact hBridge33
theorem q11EdgeS004G013082P05AtanP0_exact : (q11EdgeS004G013082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_06a3169dcf4a86ea : q11EdgeS004G013082P05AtanP1 = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanP1_exact : (q11EdgeS004G013082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G013082P05AtanP1 = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06a3169dcf4a86ea
  have hBridge2 : q11EdgeS004G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge10 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2022673682591657449201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P05AtanP0 * (q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2022673682591657449201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2022673682591657449201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P05AtanP0 * (q11EdgeS004G013082P05AtanDown ^ 2)) = q11EdgeS004G013082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05AtanDown ^ 2) 0 q11EdgeS004G013082P05AtanP0 q11EdgeS004G013082P05AtanP1 q11EdgeS004G013082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9addb6234ccb4ca0 : q11EdgeS004G013082P05AtanP2 = N3.frac (4091208826248897026866287793359033895538401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanP2_exact : (q11EdgeS004G013082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G013082P05AtanP2 = N3.frac (4091208826248897026866287793359033895538401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9addb6234ccb4ca0
  have hBridge2 : q11EdgeS004G013082P05AtanP1 = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06a3169dcf4a86ea
  have hBridge3 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge10 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2022673682591657449201 : Int) * (2022673682591657449201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4091208826248897026866287793359033895538401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P05AtanP1 * (q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (4091208826248897026866287793359033895538401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4091208826248897026866287793359033895538401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4091208826248897026866287793359033895538401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P05AtanP1 * (q11EdgeS004G013082P05AtanDown ^ 2)) = q11EdgeS004G013082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05AtanDown ^ 2) 1 q11EdgeS004G013082P05AtanP1 q11EdgeS004G013082P05AtanP2 q11EdgeS004G013082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a80b8a106d23f7b5 : q11EdgeS004G013082P05AtanP3 = N3.frac (8275180422840348976057526880720592839770229905266430630202267601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanP3_exact : (q11EdgeS004G013082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G013082P05AtanP3 = N3.frac (8275180422840348976057526880720592839770229905266430630202267601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a80b8a106d23f7b5
  have hBridge2 : q11EdgeS004G013082P05AtanP2 = N3.frac (4091208826248897026866287793359033895538401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9addb6234ccb4ca0
  have hBridge3 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge10 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4091208826248897026866287793359033895538401 : Int) * (2022673682591657449201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8275180422840348976057526880720592839770229905266430630202267601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P05AtanP2 * (q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (8275180422840348976057526880720592839770229905266430630202267601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8275180422840348976057526880720592839770229905266430630202267601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8275180422840348976057526880720592839770229905266430630202267601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P05AtanP2 * (q11EdgeS004G013082P05AtanDown ^ 2)) = q11EdgeS004G013082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05AtanDown ^ 2) 2 q11EdgeS004G013082P05AtanP2 q11EdgeS004G013082P05AtanP3 q11EdgeS004G013082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40c8a17532527eae : q11EdgeS004G013082P05AtanP4 = N3.frac (16737989659976877702222981214075964908124523100842721566476065236223465441493665636801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanP4_exact : (q11EdgeS004G013082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G013082P05AtanP4 = N3.frac (16737989659976877702222981214075964908124523100842721566476065236223465441493665636801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40c8a17532527eae
  have hBridge2 : q11EdgeS004G013082P05AtanP3 = N3.frac (8275180422840348976057526880720592839770229905266430630202267601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a80b8a106d23f7b5
  have hBridge3 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge10 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8275180422840348976057526880720592839770229905266430630202267601 : Int) * (2022673682591657449201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16737989659976877702222981214075964908124523100842721566476065236223465441493665636801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P05AtanP3 * (q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (16737989659976877702222981214075964908124523100842721566476065236223465441493665636801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16737989659976877702222981214075964908124523100842721566476065236223465441493665636801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16737989659976877702222981214075964908124523100842721566476065236223465441493665636801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P05AtanP3 * (q11EdgeS004G013082P05AtanDown ^ 2)) = q11EdgeS004G013082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05AtanDown ^ 2) 3 q11EdgeS004G013082P05AtanP3 q11EdgeS004G013082P05AtanP4 q11EdgeS004G013082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_418b93a5dc6a54c3 : q11EdgeS004G013082P05AtanP5 = N3.frac (33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanP5_exact : (q11EdgeS004G013082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G013082P05AtanP5 = N3.frac (33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_418b93a5dc6a54c3
  have hBridge2 : q11EdgeS004G013082P05AtanP4 = N3.frac (16737989659976877702222981214075964908124523100842721566476065236223465441493665636801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40c8a17532527eae
  have hBridge3 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge10 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16737989659976877702222981214075964908124523100842721566476065236223465441493665636801 : Int) * (2022673682591657449201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P05AtanP4 * (q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P05AtanP4 * (q11EdgeS004G013082P05AtanDown ^ 2)) = q11EdgeS004G013082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05AtanDown ^ 2) 4 q11EdgeS004G013082P05AtanP4 q11EdgeS004G013082P05AtanP5 q11EdgeS004G013082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c657a74570ce7369 : q11EdgeS004G013082P05AtanP6 = N3.frac (68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanP6_exact : (q11EdgeS004G013082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G013082P05AtanP6 = N3.frac (68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c657a74570ce7369
  have hBridge2 : q11EdgeS004G013082P05AtanP5 = N3.frac (33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_418b93a5dc6a54c3
  have hBridge3 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44974144601 : Int) * (44974144601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2022673682591657449201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082P05AtanDown ^ 2) = (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanDown) := pow_two q11EdgeS004G013082P05AtanDown
  have hBridge10 : (q11EdgeS004G013082P05AtanDown ^ 2) = N3.frac (2022673682591657449201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33855491184726515523793689779229445280860948368659348592484154171732216331428995322799870885350866973646001 : Int) * (2022673682591657449201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082P05AtanP5 * (q11EdgeS004G013082P05AtanDown ^ 2)) = N3.frac (68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082P05AtanP5 * (q11EdgeS004G013082P05AtanDown ^ 2)) = q11EdgeS004G013082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082P05AtanDown ^ 2) 5 q11EdgeS004G013082P05AtanP5 q11EdgeS004G013082P05AtanP6 q11EdgeS004G013082P05AtanP5_exact hBridge19
def q11EdgeS004G013082P05AtanSeries : QI := ⟨((6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599 : Rat) / (45045 * 2 ^ 520)), ((6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G013082P05AtanShifted : QI := ⟨((7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G013082P05AtanPositive : QI := ⟨((3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651 : Rat) / (859165191650390625 * 2 ^ 520)), ((15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G013082P05AtanValue : QI := ⟨((1172373801467 : Rat) / 1099511627776), ((1172373801469 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ab98cac62c9ac628 : q11EdgeS004G013082P05AtanSeries.lo = N3.frac (6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_815dbdc202bae6f9 : q11EdgeS004G013082P05AtanSeries.hi = N3.frac (6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanSeries_exact : atser q11EdgeS004G013082P05AtanRatio = q11EdgeS004G013082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082P05AtanRatio q11EdgeS004G013082P05AtanDown q11EdgeS004G013082P05AtanUp q11EdgeS004G013082P05AtanH0 q11EdgeS004G013082P05AtanP6 q11EdgeS004G013082P05AtanSeries
    q11EdgeS004G013082P05AtanDown_exact q11EdgeS004G013082P05AtanUp_exact q11EdgeS004G013082P05AtanH0_exact q11EdgeS004G013082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P05AtanDown = N3.frac (44974144601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082P05AtanUp = N3.frac (22487072301) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082P05AtanH0 = N3.frac (8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2586541d857e04b
  have hBridge7 : q11EdgeS004G013082P05AtanP6 = N3.frac (68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c657a74570ce7369
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (44974144601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44974144601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44974144601 : Int) * (8942510763468405359079721831783563544472761137053571440457803910977608202180512203415695984326914680941115215088722810892853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (402181772172226970914134737949490584584190053683580501046633134731210282557989999340662637312173690516835494449601436741502348739436653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanH0) = N3.frac (402181772172226970914134737949490584584190053683580501046633134731210282557989999340662637312173690516835494449601436741502348739436653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44974144601 : Int) * (68478611030560176873344172779716492126415336993032493758256194005524706622371124305415986772735169168915593278766949442414295201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3079766954564047024733916889035697636677881337708787903775444006808377548512621245998724276574094822481006886482968487202796834919274359801 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanP6) = N3.frac (3079766954564047024733916889035697636677881337708787903775444006808377548512621245998724276574094822481006886482968487202796834919274359801) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3079766954564047024733916889035697636677881337708787903775444006808377548512621245998724276574094822481006886482968487202796834919274359801 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3079766954564047024733916889035697636677881337708787903775444006808377548512621245998724276574094822481006886482968487202796834919274359801 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanP6) / (13 : Rat)) = N3.frac (3079766954564047024733916889035697636677881337708787903775444006808377548512621245998724276574094822481006886482968487202796834919274359801) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((402181772172226970914134737949490584584190053683580501046633134731210282557989999340662637312173690516835494449601436741502348739436653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3079766954564047024733916889035697636677881337708787903775444006808377548512621245998724276574094822481006886482968487202796834919274359801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanH0) - ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanP6) / (13 : Rat))) = N3.frac (6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((402181772172226970914134737949490584584190053683580501046633134731210282557989999340662637312173690516835494449601436741502348739436653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3079766954564047024733916889035697636677881337708787903775444006808377548512621245998724276574094822481006886482968487202796834919274359801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6320703071245856168189847347586246413716225814412392403912302558849111889559988608929713697774267777660762866208970799252695490473797357526972224463041175006529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanH0) + ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanP6) / (13 : Rat))) = N3.frac (6320703071245856168189847347586246413716225814412392403912302558849111889559988608929713697774267777660762866208970799252695490473797357526972224463041175006529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22487072301 : Int) * 1099511627776 - (44974144601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G013082P05AtanUp - q11EdgeS004G013082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6320703071245856168189847347586246413716225814412392403912302558849111889559988608929713697774267777660762866208970799252695490473797357526972224463041175006529 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanH0) + ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P05AtanUp - q11EdgeS004G013082P05AtanDown)) = N3.frac (6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082P05AtanSeries.lo = N3.frac (6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab98cac62c9ac628
  have hBridge52 : q11EdgeS004G013082P05AtanSeries.hi = N3.frac (6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_815dbdc202bae6f9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanH0) - ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanP6) / (13 : Rat))) = q11EdgeS004G013082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanH0) + ((q11EdgeS004G013082P05AtanDown * q11EdgeS004G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G013082P05AtanUp - q11EdgeS004G013082P05AtanDown)) = q11EdgeS004G013082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_01b9bb32f6895136 : q11EdgeS004G013082P05AtanShifted.lo = N3.frac (7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63159550c1f97cf7 : q11EdgeS004G013082P05AtanShifted.hi = N3.frac (1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanShifted_exact : atanS q11EdgeS004G013082P05AtanReduced = q11EdgeS004G013082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082P05AtanReduced q11EdgeS004G013082P05AtanRatio q11EdgeS004G013082P05AtanIndex q11EdgeS004G013082P05AtanSeries q11EdgeS004G013082P05AtanShifted
    q11EdgeS004G013082P05AtanIndex_exact q11EdgeS004G013082P05AtanRatio_exact q11EdgeS004G013082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082P05AtanSeries.lo = N3.frac (6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab98cac62c9ac628
  have hBridge9 : q11EdgeS004G013082P05AtanSeries.hi = N3.frac (6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_815dbdc202bae6f9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6320703071245856146847062352457400532310181773395007781734584888527211716396161641747657286581802542889603629550493679459317767146825741211590158472469861585599 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G013082P05AtanSeries.lo) = N3.frac (7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6320703071386475331638831217648830460932258990654838007248646184339562614806313478904850040132586966073257862049865203365059251802122811591445765274663015984449 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G013082P05AtanSeries.hi) = N3.frac (1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082P05AtanShifted.lo = N3.frac (7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b9bb32f6895136
  have hBridge21 : q11EdgeS004G013082P05AtanShifted.hi = N3.frac (1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63159550c1f97cf7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G013082P05AtanSeries.lo) = q11EdgeS004G013082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G013082P05AtanSeries.hi) = q11EdgeS004G013082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_69ee19fd489686c2 : q11EdgeS004G013082P05AtanPositive.lo = N3.frac (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_782a1a3b1dc5cd3d : q11EdgeS004G013082P05AtanPositive.hi = N3.frac (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082P05AtanPositive_exact : atanP q11EdgeS004G013082P05AtanMagnitude = q11EdgeS004G013082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082P05AtanMagnitude q11EdgeS004G013082P05AtanReduced q11EdgeS004G013082P05AtanShifted q11EdgeS004G013082P05AtanPositive
    q11EdgeS004G013082P05AtanReduced_exact q11EdgeS004G013082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P05AtanMagnitude = N3.frac (3531179042696262568837) (1949907228025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1949907228025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949907228024999999999 rfl
  have hInt7 : (1 : Int) * 1949907228025000000000 < (3531179042696262568837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581271814671262568836 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082P05AtanShifted.lo = N3.frac (7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b9bb32f6895136
  have hBridge24 : q11EdgeS004G013082P05AtanShifted.hi = N3.frac (1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63159550c1f97cf7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1487853529181103988857601124225153190314681341670351526282227868320749407981052839451831628072307619091933282196710982584176073863712729463135961441801359327281266392679782781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P05AtanShifted.hi) = N3.frac (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7439267645892109453780271201256178855747471623245180625619474059129245573679331251967953768918852192709881504404902613600638666206093812224566078993129571474937950219759288463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P05AtanShifted.lo) = N3.frac (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082P05AtanPositive.lo = N3.frac (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69ee19fd489686c2
  have hBridge46 : q11EdgeS004G013082P05AtanPositive.hi = N3.frac (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_782a1a3b1dc5cd3d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082P05AtanShifted.hi) = q11EdgeS004G013082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082P05AtanShifted.lo) = q11EdgeS004G013082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082P05AtanValue_exact : atanI q11EdgeS004G013082P05AtanArgument = q11EdgeS004G013082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082P05AtanArgument q11EdgeS004G013082P05AtanMagnitude q11EdgeS004G013082P05AtanPositive q11EdgeS004G013082P05AtanValue
    q11EdgeS004G013082P05AtanMagnitude_exact q11EdgeS004G013082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P05AtanArgument = N3.frac (3531179042696262568837) (1949907228025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1949907228025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949907228024999999999 rfl
  have hInt7 : (0 : Int) * 1949907228025000000000 ≤ (3531179042696262568837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3531179042696262568837 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082P05AtanPositive.lo = N3.frac (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69ee19fd489686c2
  have hBridge10 : q11EdgeS004G013082P05AtanPositive.hi = N3.frac (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_782a1a3b1dc5cd3d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1172373801467 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2035009480896766262884662845440764882898286407771380941265939063461288441154278649740791670878930370312674809776050693052559532234134244945593488012672971194081172486331826176 rfl
  have hInt13 : (3144421066510995397136992601347926501071205221116033785295328597013774022855887491069889561467669851205402083002859636297869769228233689618284792953921629501415717553749419651 : Int) * 1099511627776 < ((1172373801467 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 913988117756867947810219752431219193333686411508816127579558130056518496026692656753546355297476684864559003954468174919644294188053905656150182492595867205918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G013082P05AtanPositive.lo) = N3.frac (1172373801467) 1099511627776 := root129_rdn_cert (1172373801467 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1172373801469 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10175049739710757719740959031902567447659167157056196306952095589101041488544699025205643092825128724067191042279067388146792002118437592886373544385740935805000089241839992831 rfl
  have hInt17 : (15722105332568387476266422366575560456449333255633545534174107588025376507226507830478597352210559441439153772247360657189021394596901254881842788646040076433590561275018444657 : Int) * 1099511627776 ≤ (1172373801469 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4569938253557413333733453957457352933500696939344789037275390378487993197360157507266047038056906551818978026373526951714227129992503160122344808140603256194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G013082P05AtanPositive.hi) = N3.frac (1172373801469) 1099511627776 := root129_rup_cert (1172373801469 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082P05AtanValue.lo = N3.frac (1172373801467) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082P05AtanValue.hi = N3.frac (1172373801469) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1172373801467 : Int) * 1099511627776 = (1172373801467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082P05AtanPositive.lo) = q11EdgeS004G013082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1172373801469 : Int) * 1099511627776 = (1172373801469 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082P05AtanPositive.hi) = q11EdgeS004G013082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082P05 : EV := ⟨⟨((-29608080795 : Rat) / 549755813888), ((-29608080793 : Rat) / 549755813888)⟩, ⟨((810685842441 : Rat) / 2199023255552), ((810685842443 : Rat) / 2199023255552)⟩, ⟨((1172373801467 : Rat) / 1099511627776), ((1172373801469 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082P05AtU_exact : edge q11EdgeS004G013082P05U q11EdgeS004G013082Y = q11EdgeS004G013082P05 := by
  refine q11Edge082_exact q11EdgeS004G013082P05U q11EdgeS004G013082Y q11EdgeS004G013082P05LogArgument q11EdgeS004G013082P05AtanArgument q11EdgeS004G013082P05LogValue q11EdgeS004G013082P05AtanValue q11EdgeS004G013082P05
    q11EdgeS004G013082P05LogArgument_exact q11EdgeS004G013082P05AtanArgument_exact q11EdgeS004G013082P05LogValue_exact q11EdgeS004G013082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082P05U = N3.frac (3531179042696262568837) (2790012638805830502500) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (2790012638805830502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2790012638805830502499 rfl
  have hInt18 : (0 : Int) * 2790012638805830502500 ≤ (3531179042696262568837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3531179042696262568837 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082P05LogValue.lo = N3.frac (810685842441) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G013082P05LogValue.hi = N3.frac (810685842443) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (810685842441 : Int) * (2199023255552 : Int) = (810685842441 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.lo) = N3.frac (810685842441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (810685842443 : Int) * (2199023255552 : Int) = (810685842443 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.hi) = N3.frac (810685842443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082P05AtanValue.lo = N3.frac (1172373801467) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082P05AtanValue.hi = N3.frac (1172373801469) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((810685842441 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1388337413111 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1388337413111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3531179042696262568837 : Int) * (-1388337413111 : Int) * (6135302676018023681206654074880000 : Int) = (-4902467977368706593327180143821907 : Int) * 2790012638805830502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4902467977368706593327180143821907) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1172373801467 : Int) * (9586410431278162001885396992 : Int) = (7143812966961405151602109375 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082P05AtanValue.lo) = N3.frac (7143812966961405151602109375) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4902467977368706593327180143821907 : Int) * 9586410431278162001885396992 + (7143812966961405151602109375 : Int) * 6135302676018023681206654074880000) * (6135302676018023681206654074880000 : Int) = (-330427678513407296301830143821907 : Int) * 6135302676018023681206654074880000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P05AtanValue.lo)) = N3.frac (-330427678513407296301830143821907) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((810685842443 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1388337413109 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1388337413109) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2790012638805830502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3531179042696262568837 : Int) * (-1388337413109 : Int) * (6135302676018023681206654074880000 : Int) = (-4902467977361644235241787618684233 : Int) * 2790012638805830502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4902467977361644235241787618684233) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1172373801469 : Int) * (9586410431278162001885396992 : Int) = (7143812966973592071777265625 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082P05AtanValue.hi) = N3.frac (7143812966973592071777265625) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4902467977361644235241787618684233 : Int) * 9586410431278162001885396992 + (7143812966973592071777265625 : Int) * 6135302676018023681206654074880000) * (6135302676018023681206654074880000 : Int) = (-330427678498545309304337618684233 : Int) * 6135302676018023681206654074880000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P05AtanValue.hi)) = N3.frac (-330427678498545309304337618684233) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6135302676018023681206654074880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-59216161590 : Int) * 6135302676018023681206654074880000 ≤ (-330427678513407296301830143821907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2121431861879467439836884440711168 rfl
  have hInt80 : (-330427678513407296301830143821907 : Int) * 1099511627776 < ((-59216161590 : Int)+1) * 6135302676018023681206654074880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4013870814138556241369769634168831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P05AtanValue.lo))) = N3.frac (-59216161590) 1099511627776 := root129_rdn_cert (-59216161590 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6135302676018023681206654074880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-59216161586 : Int)-1) * 6135302676018023681206654074880000 < (-330427678498545309304337618684233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56451349424149540733460458504191 rfl
  have hInt84 : (-330427678498545309304337618684233 : Int) * 1099511627776 ≤ (-59216161586 : Int) * 6135302676018023681206654074880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6078851326593874140473193616375808 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P05AtanValue.hi))) = N3.frac (-59216161586) 1099511627776 := root129_rup_cert (-59216161586 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082P05.g.lo = N3.frac (-29608080795) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-59216161590 : Int) * 549755813888 = (-29608080795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P05AtanValue.lo))) = q11EdgeS004G013082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082P05.g.hi = N3.frac (-29608080793) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-59216161586 : Int) * 549755813888 = (-29608080793 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082P05AtanValue.hi))) = q11EdgeS004G013082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082P05.l.lo = N3.frac (810685842441) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (810685842441 : Int) * 2199023255552 = (810685842441 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.lo) = q11EdgeS004G013082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082P05.l.hi = N3.frac (810685842443) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (810685842443 : Int) * 2199023255552 = (810685842443 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082P05LogValue.hi) = q11EdgeS004G013082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082P05.a.lo = N3.frac (1172373801467) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1172373801467 : Int) * 1099511627776 = (1172373801467 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082P05AtanValue.lo = q11EdgeS004G013082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082P05.a.hi = N3.frac (1172373801469) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1172373801469 : Int) * 1099511627776 = (1172373801469 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082P05AtanValue.hi = q11EdgeS004G013082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082P05_exact : edge (q11EdgeS004G013082X - pinnedEdge 5) q11EdgeS004G013082Y = q11EdgeS004G013082P05 := by
  rw [q11EdgeS004G013082P05U_exact]
  exact q11EdgeS004G013082P05AtU_exact

end Li2Lean.P0.Q11Data
end
