/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G005.Coordinates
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
def q11EdgeS004G005082F00U : Rat := ((587029355413564790709 : Rat) / 216436121822655205000)
def q11EdgeS004G005082F00LogArgument : Rat := ((361841997407302601960364361504178972722681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082F00AtanArgument : Rat := ((587029355413564790709 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082F00U_exact : q11EdgeS004G005082X + frequencyEdge 0 = q11EdgeS004G005082F00U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 2 + (1 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (587029355413564790709 : Int) * 216436121822655205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G005082X + frequencyEdge 0) = N3.frac (587029355413564790709) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082F00U = N3.frac (587029355413564790709) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (587029355413564790709 : Int) * 216436121822655205000 = (587029355413564790709 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X + frequencyEdge 0) = q11EdgeS004G005082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082F00LogArgument_exact : q11EdgeS004G005082F00U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082F00LogArgument := by
  have hBridge1 : q11EdgeS004G005082F00U = N3.frac (587029355413564790709) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (587029355413564790709 : Int) * (587029355413564790709 : Int) * (46844594829631244658081196313592025000000 : Int) = (344603464117265369852264361504178972722681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082F00U * q11EdgeS004G005082F00U) = N3.frac (344603464117265369852264361504178972722681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00U ^ 2) = (q11EdgeS004G005082F00U * q11EdgeS004G005082F00U) := pow_two q11EdgeS004G005082F00U
  have hBridge8 : (q11EdgeS004G005082F00U ^ 2) = N3.frac (344603464117265369852264361504178972722681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((344603464117265369852264361504178972722681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (361841997407302601960364361504178972722681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082F00U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (361841997407302601960364361504178972722681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082F00LogArgument = N3.frac (361841997407302601960364361504178972722681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361841997407302601960364361504178972722681 : Int) * 46844594829631244658081196313592025000000 = (361841997407302601960364361504178972722681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082F00U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082F00AtanArgument_exact : q11EdgeS004G005082F00U / q11EdgeS004G005082Y = q11EdgeS004G005082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G005082F00U = N3.frac (587029355413564790709) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (587029355413564790709 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (587029355413564790709 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082F00U / q11EdgeS004G005082Y) = N3.frac (587029355413564790709) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082F00AtanArgument = N3.frac (587029355413564790709) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (587029355413564790709 : Int) * 131295595090000000000 = (587029355413564790709 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082F00U / q11EdgeS004G005082Y) = q11EdgeS004G005082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082F00LogK : Int := 3
def q11EdgeS004G005082F00LogDown : Rat := ((1061620569603 : Rat) / 1099511627776)
def q11EdgeS004G005082F00LogUp : Rat := ((265405142401 : Rat) / 274877906944)
def q11EdgeS004G005082F00LogY : Rat := ((-37891058173 : Rat) / 2161132197379)
theorem q11EdgeS004G005082F00LogK_exact : logRed q11EdgeS004G005082F00LogArgument = q11EdgeS004G005082F00LogK := by
  have hBridge1 : q11EdgeS004G005082F00LogArgument = N3.frac (361841997407302601960364361504178972722681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-20731931434680975455280870552307317212279 : Int) * 361841997407302601960364361504178972722681 + (160139787903364842400097142748349488581579 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082F00LogArgument.num = (361841997407302601960364361504178972722681 : Int) ∧ q11EdgeS004G005082F00LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-20731931434680975455280870552307317212279) (160139787903364842400097142748349488581579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 361841997407302601960364361504178972722681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (361841997407302601960364361504178972722681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 361841997407302601960364361504178972722681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374756758637049957264649570508736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (361841997407302601960364361504178972722681 : Int) * 1 * (374756758637049957264649570508736200000000 : Int) = (361841997407302601960364361504178972722681 : Int) * 46844594829631244658081196313592025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082F00LogArgument / pow2z (3 : Int)) = N3.frac (361841997407302601960364361504178972722681) (374756758637049957264649570508736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (374756758637049957264649570508736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374756758637049957264649570508736199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (361841997407302601960364361504178972722681 : Int) * 3 ≤ (4 : Int) * 374756758637049957264649570508736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413501042326292023177505197522407881831957 rfl
  have hBridge42 : (q11EdgeS004G005082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (374756758637049957264649570508736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374756758637049957264649570508736199999999 rfl
  have hInt45 : (2 : Int) * 374756758637049957264649570508736200000000 ≤ (361841997407302601960364361504178972722681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336012474947807891351793943495064518168043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G005082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G005082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 361841997407302601960364361504178972722681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G005082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G005082F00LogDown_exact : rdn (q11EdgeS004G005082F00LogArgument / pow2z q11EdgeS004G005082F00LogK) = q11EdgeS004G005082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogArgument = N3.frac (361841997407302601960364361504178972722681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (374756758637049957264649570508736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361841997407302601960364361504178972722681 : Int) * 1 * (374756758637049957264649570508736200000000 : Int) = (361841997407302601960364361504178972722681 : Int) * 46844594829631244658081196313592025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F00LogArgument / pow2z q11EdgeS004G005082F00LogK) = N3.frac (361841997407302601960364361504178972722681) (374756758637049957264649570508736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (374756758637049957264649570508736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1061620569603 : Int) * 374756758637049957264649570508736200000000 ≤ (361841997407302601960364361504178972722681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183489979976342891844898993080760344787456 rfl
  have hInt18 : (361841997407302601960364361504178972722681 : Int) * 1099511627776 < ((1061620569603 : Int)+1) * 374756758637049957264649570508736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191266778660707065419750577427975855212543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082F00LogArgument / pow2z q11EdgeS004G005082F00LogK)) = N3.frac (1061620569603) 1099511627776 := root129_rdn_cert (1061620569603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F00LogDown = N3.frac (1061620569603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1061620569603 : Int) * 1099511627776 = (1061620569603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082F00LogArgument / pow2z q11EdgeS004G005082F00LogK)) = q11EdgeS004G005082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F00LogUp_exact : rup (q11EdgeS004G005082F00LogArgument / pow2z q11EdgeS004G005082F00LogK) = q11EdgeS004G005082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogArgument = N3.frac (361841997407302601960364361504178972722681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (374756758637049957264649570508736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361841997407302601960364361504178972722681 : Int) * 1 * (374756758637049957264649570508736200000000 : Int) = (361841997407302601960364361504178972722681 : Int) * 46844594829631244658081196313592025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F00LogArgument / pow2z q11EdgeS004G005082F00LogK) = N3.frac (361841997407302601960364361504178972722681) (374756758637049957264649570508736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (374756758637049957264649570508736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1061620569604 : Int)-1) * 374756758637049957264649570508736200000000 < (361841997407302601960364361504178972722681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183489979976342891844898993080760344787455 rfl
  have hInt18 : (361841997407302601960364361504178972722681 : Int) * 1099511627776 ≤ (1061620569604 : Int) * 374756758637049957264649570508736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191266778660707065419750577427975855212544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082F00LogArgument / pow2z q11EdgeS004G005082F00LogK)) = N3.frac (1061620569604) 1099511627776 := root129_rup_cert (1061620569604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F00LogUp = N3.frac (265405142401) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1061620569604 : Int) * 274877906944 = (265405142401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082F00LogArgument / pow2z q11EdgeS004G005082F00LogK)) = q11EdgeS004G005082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F00LogY_exact : logCoordinate q11EdgeS004G005082F00LogDown = q11EdgeS004G005082F00LogY := by
  have hBridge1 : q11EdgeS004G005082F00LogDown = N3.frac (1061620569603) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1061620569603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-37891058173 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082F00LogDown - (1 : Rat)) = N3.frac (-37891058173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1061620569603 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2161132197379 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082F00LogDown + (1 : Rat)) = N3.frac (2161132197379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-37891058173 : Int) * 1099511627776 * (2161132197379 : Int) = (-37891058173 : Int) * 1099511627776 * (2161132197379 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082F00LogDown - (1 : Rat)) / (q11EdgeS004G005082F00LogDown + (1 : Rat))) = N3.frac (-37891058173) (2161132197379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082F00LogDown = ((q11EdgeS004G005082F00LogDown - (1 : Rat)) / (q11EdgeS004G005082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082F00LogDown = N3.frac (-37891058173) (2161132197379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt23 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-37891058173 : Int) * 2161132197379 = (-37891058173 : Int) * 2161132197379 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082F00LogDown = q11EdgeS004G005082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082F00LogH0 : Rat := ((7701247539409913119398236615869458621253974831407963261288984759646839562895371676201359016920062929226424838366676133007736908 : Rat) / 7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465)
def q11EdgeS004G005082F00LogH1 : Rat := ((549683582975201797570356734632370387786854740913306229066891655608493165197265436000700463230514844867 : Rat) / 1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865)
def q11EdgeS004G005082F00LogH2 : Rat := ((70618194409255024492125741484565552912693729174173701520541099551359929516128 : Rat) / 353013440605240237299392076154930712871927639640258647553076923980109568063265)
def q11EdgeS004G005082F00LogH3 : Rat := ((2160052862320834946470447048890078506330532907287455 : Rat) / 15116754821353931408731702811186312119190573893534533)
def q11EdgeS004G005082F00LogH4 : Rat := ((51388337710635262190047412 : Rat) / 462378745080270316432494459)
def q11EdgeS004G005082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F00LogP1 : Rat := ((1435732289469670097929 : Rat) / 4670492374548185014469641)
def q11EdgeS004G005082F00LogP2 : Rat := ((2061327207025820570769504659850636450089041 : Rat) / 21813499020712743735543582700124548512540510668881)
def q11EdgeS004G005082F00LogP3 : Rat := ((2959514030289302001361716620988416597072043344771145807239696089 : Rat) / 101879780838453170937775490953803957538795855596034241718059718320377941721)
def q11EdgeS004G005082F00LogP4 : Rat := ((4249069854424870139055564464401657940131012089216968883387798398904123540296828299681 : Rat) / 475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161)
def q11EdgeS004G005082F00LogP5 : Rat := ((6100526790209976637908884398845786179347222065869443819620554530318445437346158143594105625048273829460649 : Rat) / 2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201)
def q11EdgeS004G005082F00LogP6 : Rat := ((8758723295479227563957854537390717458663792351845049895271733234553371224558554584971769285132098353613925749030751861081895921 : Rat) / 10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841)
theorem q11EdgeS004G005082F00LogH6_exact : hsum (q11EdgeS004G005082F00LogY ^ 2) 6 0 = q11EdgeS004G005082F00LogH6 := by
  have hBridge1 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt2 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge6 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge8 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082F00LogH5_exact : hsum (q11EdgeS004G005082F00LogY ^ 2) 5 1 = q11EdgeS004G005082F00LogH5 := by
  have hBridge1 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt2 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge6 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge8 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1435732289469670097929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4670492374548185014469641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH6)) = q11EdgeS004G005082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 5 0 q11EdgeS004G005082F00LogH6 q11EdgeS004G005082F00LogH5 q11EdgeS004G005082F00LogH6_exact hBridge32
theorem q11EdgeS004G005082F00LogH4_exact : hsum (q11EdgeS004G005082F00LogY ^ 2) 4 2 = q11EdgeS004G005082F00LogH4 := by
  have hBridge1 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt2 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge6 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge8 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogH4 = N3.frac (51388337710635262190047412) (462378745080270316432494459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51375416120030035159166051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1435732289469670097929 : Int) * (1 : Int) * (51375416120030035159166051 : Int) = (1435732289469670097929 : Int) * 4670492374548185014469641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH5) = N3.frac (1435732289469670097929) (51375416120030035159166051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51375416120030035159166051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462378745080270316432494459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51375416120030035159166051 + (1435732289469670097929 : Int) * 9) * (462378745080270316432494459 : Int) = (51388337710635262190047412 : Int) * 9 * 51375416120030035159166051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH5)) = N3.frac (51388337710635262190047412) (462378745080270316432494459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462378745080270316432494459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462378745080270316432494459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51388337710635262190047412 : Int) * 462378745080270316432494459 = (51388337710635262190047412 : Int) * 462378745080270316432494459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH5)) = q11EdgeS004G005082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 4 1 q11EdgeS004G005082F00LogH5 q11EdgeS004G005082F00LogH4 q11EdgeS004G005082F00LogH5_exact hBridge32
theorem q11EdgeS004G005082F00LogH3_exact : hsum (q11EdgeS004G005082F00LogY ^ 2) 3 3 = q11EdgeS004G005082F00LogH3 := by
  have hBridge1 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt2 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge6 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge8 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogH3 = N3.frac (2160052862320834946470447048890078506330532907287455) (15116754821353931408731702811186312119190573893534533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F00LogH4 = N3.frac (51388337710635262190047412) (462378745080270316432494459) := rfl
  have hInt19 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462378745080270316432494459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2159536403050561629818814687312330302741510556219219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1435732289469670097929 : Int) * (51388337710635262190047412 : Int) * (2159536403050561629818814687312330302741510556219219 : Int) = (73779895753330950233194511106886227003193009748 : Int) * 4670492374548185014469641 * 462378745080270316432494459 := rfl
  have hBridge23 : ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH4) = N3.frac (73779895753330950233194511106886227003193009748) (2159536403050561629818814687312330302741510556219219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2159536403050561629818814687312330302741510556219219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15116754821353931408731702811186312119190573893534533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2159536403050561629818814687312330302741510556219219 + (73779895753330950233194511106886227003193009748 : Int) * 7) * (15116754821353931408731702811186312119190573893534533 : Int) = (2160052862320834946470447048890078506330532907287455 : Int) * 7 * 2159536403050561629818814687312330302741510556219219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH4)) = N3.frac (2160052862320834946470447048890078506330532907287455) (15116754821353931408731702811186312119190573893534533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15116754821353931408731702811186312119190573893534533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15116754821353931408731702811186312119190573893534533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2160052862320834946470447048890078506330532907287455 : Int) * 15116754821353931408731702811186312119190573893534533 = (2160052862320834946470447048890078506330532907287455 : Int) * 15116754821353931408731702811186312119190573893534533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH4)) = q11EdgeS004G005082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 3 2 q11EdgeS004G005082F00LogH4 q11EdgeS004G005082F00LogH3 q11EdgeS004G005082F00LogH4_exact hBridge32
theorem q11EdgeS004G005082F00LogH2_exact : hsum (q11EdgeS004G005082F00LogY ^ 2) 2 4 = q11EdgeS004G005082F00LogH2 := by
  have hBridge1 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt2 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge6 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge8 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogH2 = N3.frac (70618194409255024492125741484565552912693729174173701520541099551359929516128) (353013440605240237299392076154930712871927639640258647553076923980109568063265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F00LogH3 = N3.frac (2160052862320834946470447048890078506330532907287455) (15116754821353931408731702811186312119190573893534533) := rfl
  have hInt19 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15116754821353931408731702811186312119190573893534533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70602688121048047459878415230986142574385527928051729510615384796021913612653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1435732289469670097929 : Int) * (2160052862320834946470447048890078506330532907287455 : Int) * (70602688121048047459878415230986142574385527928051729510615384796021913612653 : Int) = (3101257641395406449465250715882067661640249224394401985142951067603180695 : Int) * 4670492374548185014469641 * 15116754821353931408731702811186312119190573893534533 := rfl
  have hBridge23 : ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH3) = N3.frac (3101257641395406449465250715882067661640249224394401985142951067603180695) (70602688121048047459878415230986142574385527928051729510615384796021913612653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70602688121048047459878415230986142574385527928051729510615384796021913612653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353013440605240237299392076154930712871927639640258647553076923980109568063265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70602688121048047459878415230986142574385527928051729510615384796021913612653 + (3101257641395406449465250715882067661640249224394401985142951067603180695 : Int) * 5) * (353013440605240237299392076154930712871927639640258647553076923980109568063265 : Int) = (70618194409255024492125741484565552912693729174173701520541099551359929516128 : Int) * 5 * 70602688121048047459878415230986142574385527928051729510615384796021913612653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH3)) = N3.frac (70618194409255024492125741484565552912693729174173701520541099551359929516128) (353013440605240237299392076154930712871927639640258647553076923980109568063265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353013440605240237299392076154930712871927639640258647553076923980109568063265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353013440605240237299392076154930712871927639640258647553076923980109568063265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70618194409255024492125741484565552912693729174173701520541099551359929516128 : Int) * 353013440605240237299392076154930712871927639640258647553076923980109568063265 = (70618194409255024492125741484565552912693729174173701520541099551359929516128 : Int) * 353013440605240237299392076154930712871927639640258647553076923980109568063265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH3)) = q11EdgeS004G005082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 2 3 q11EdgeS004G005082F00LogH3 q11EdgeS004G005082F00LogH2 q11EdgeS004G005082F00LogH3_exact hBridge32
theorem q11EdgeS004G005082F00LogH1_exact : hsum (q11EdgeS004G005082F00LogY ^ 2) 1 5 = q11EdgeS004G005082F00LogH1 := by
  have hBridge1 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt2 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge6 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge8 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogH1 = N3.frac (549683582975201797570356734632370387786854740913306229066891655608493165197265436000700463230514844867) (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F00LogH2 = N3.frac (70618194409255024492125741484565552912693729174173701520541099551359929516128) (353013440605240237299392076154930712871927639640258647553076923980109568063265) := rfl
  have hInt19 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353013440605240237299392076154930712871927639640258647553076923980109568063265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1435732289469670097929 : Int) * (70618194409255024492125741484565552912693729174173701520541099551359929516128 : Int) * (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 : Int) = (101388821937413973382594720954609549946330026021707383136107620068259819098425671917958375344898912 : Int) * 4670492374548185014469641 * 353013440605240237299392076154930712871927639640258647553076923980109568063265 := rfl
  have hBridge23 : ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH2) = N3.frac (101388821937413973382594720954609549946330026021707383136107620068259819098425671917958375344898912) (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 + (101388821937413973382594720954609549946330026021707383136107620068259819098425671917958375344898912 : Int) * 3) * (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 : Int) = (549683582975201797570356734632370387786854740913306229066891655608493165197265436000700463230514844867 : Int) * 3 * 1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH2)) = N3.frac (549683582975201797570356734632370387786854740913306229066891655608493165197265436000700463230514844867) (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (549683582975201797570356734632370387786854740913306229066891655608493165197265436000700463230514844867 : Int) * 1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 = (549683582975201797570356734632370387786854740913306229066891655608493165197265436000700463230514844867 : Int) * 1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH2)) = q11EdgeS004G005082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 1 4 q11EdgeS004G005082F00LogH2 q11EdgeS004G005082F00LogH1 q11EdgeS004G005082F00LogH2_exact hBridge32
theorem q11EdgeS004G005082F00LogH0_exact : hsum (q11EdgeS004G005082F00LogY ^ 2) 0 6 = q11EdgeS004G005082F00LogH0 := by
  have hBridge1 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt2 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge6 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge8 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F00LogH0 = N3.frac (7701247539409913119398236615869458621253974831407963261288984759646839562895371676201359016920062929226424838366676133007736908) (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F00LogH1 = N3.frac (549683582975201797570356734632370387786854740913306229066891655608493165197265436000700463230514844867) (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865) := rfl
  have hInt19 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1435732289469670097929 : Int) * (549683582975201797570356734632370387786854740913306229066891655608493165197265436000700463230514844867 : Int) * (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 : Int) = (789198469068877849308529538603704992175288667127214874559817150326794290090798967952195513606763281547449381452772132980443 : Int) * 4670492374548185014469641 * 1648746582459793150790922419734247334710725232661853565051266643965274716134501030986347514565509837865 := rfl
  have hBridge23 : ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH1) = N3.frac (789198469068877849308529538603704992175288667127214874559817150326794290090798967952195513606763281547449381452772132980443) (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 + (789198469068877849308529538603704992175288667127214874559817150326794290090798967952195513606763281547449381452772132980443 : Int) * 1) * (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 : Int) = (7701247539409913119398236615869458621253974831407963261288984759646839562895371676201359016920062929226424838366676133007736908 : Int) * 1 * 7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH1)) = N3.frac (7701247539409913119398236615869458621253974831407963261288984759646839562895371676201359016920062929226424838366676133007736908) (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7701247539409913119398236615869458621253974831407963261288984759646839562895371676201359016920062929226424838366676133007736908 : Int) * 7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 = (7701247539409913119398236615869458621253974831407963261288984759646839562895371676201359016920062929226424838366676133007736908 : Int) * 7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F00LogY ^ 2) * q11EdgeS004G005082F00LogH1)) = q11EdgeS004G005082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 0 5 q11EdgeS004G005082F00LogH1 q11EdgeS004G005082F00LogH0 q11EdgeS004G005082F00LogH1_exact hBridge32
theorem q11EdgeS004G005082F00LogP0_exact : (q11EdgeS004G005082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F00LogP0 := by
  have hBridge1 : q11EdgeS004G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082F00LogP1_exact : (q11EdgeS004G005082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F00LogP1 := by
  have hBridge1 : q11EdgeS004G005082F00LogP1 = N3.frac (1435732289469670097929) (4670492374548185014469641) := rfl
  have hBridge2 : q11EdgeS004G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt4 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge8 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge10 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1435732289469670097929 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 1 * 4670492374548185014469641 := rfl
  have hBridge15 : (q11EdgeS004G005082F00LogP0 * (q11EdgeS004G005082F00LogY ^ 2)) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1435732289469670097929 : Int) * 4670492374548185014469641 = (1435732289469670097929 : Int) * 4670492374548185014469641 := rfl
  have hBridge19 : (q11EdgeS004G005082F00LogP0 * (q11EdgeS004G005082F00LogY ^ 2)) = q11EdgeS004G005082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 0 q11EdgeS004G005082F00LogP0 q11EdgeS004G005082F00LogP1 q11EdgeS004G005082F00LogP0_exact hBridge19
theorem q11EdgeS004G005082F00LogP2_exact : (q11EdgeS004G005082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F00LogP2 := by
  have hBridge1 : q11EdgeS004G005082F00LogP2 = N3.frac (2061327207025820570769504659850636450089041) (21813499020712743735543582700124548512540510668881) := rfl
  have hBridge2 : q11EdgeS004G005082F00LogP1 = N3.frac (1435732289469670097929) (4670492374548185014469641) := rfl
  have hBridge3 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt4 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge8 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge10 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge9.trans hBridge8
  have hInt11 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21813499020712743735543582700124548512540510668881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1435732289469670097929 : Int) * (1435732289469670097929 : Int) * (21813499020712743735543582700124548512540510668881 : Int) = (2061327207025820570769504659850636450089041 : Int) * 4670492374548185014469641 * 4670492374548185014469641 := rfl
  have hBridge15 : (q11EdgeS004G005082F00LogP1 * (q11EdgeS004G005082F00LogY ^ 2)) = N3.frac (2061327207025820570769504659850636450089041) (21813499020712743735543582700124548512540510668881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21813499020712743735543582700124548512540510668881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21813499020712743735543582700124548512540510668881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2061327207025820570769504659850636450089041 : Int) * 21813499020712743735543582700124548512540510668881 = (2061327207025820570769504659850636450089041 : Int) * 21813499020712743735543582700124548512540510668881 := rfl
  have hBridge19 : (q11EdgeS004G005082F00LogP1 * (q11EdgeS004G005082F00LogY ^ 2)) = q11EdgeS004G005082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 1 q11EdgeS004G005082F00LogP1 q11EdgeS004G005082F00LogP2 q11EdgeS004G005082F00LogP1_exact hBridge19
theorem q11EdgeS004G005082F00LogP3_exact : (q11EdgeS004G005082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F00LogP3 := by
  have hBridge1 : q11EdgeS004G005082F00LogP3 = N3.frac (2959514030289302001361716620988416597072043344771145807239696089) (101879780838453170937775490953803957538795855596034241718059718320377941721) := rfl
  have hBridge2 : q11EdgeS004G005082F00LogP2 = N3.frac (2061327207025820570769504659850636450089041) (21813499020712743735543582700124548512540510668881) := rfl
  have hBridge3 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt4 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge8 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge10 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge9.trans hBridge8
  have hInt11 : (21813499020712743735543582700124548512540510668881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101879780838453170937775490953803957538795855596034241718059718320377941721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2061327207025820570769504659850636450089041 : Int) * (1435732289469670097929 : Int) * (101879780838453170937775490953803957538795855596034241718059718320377941721 : Int) = (2959514030289302001361716620988416597072043344771145807239696089 : Int) * 21813499020712743735543582700124548512540510668881 * 4670492374548185014469641 := rfl
  have hBridge15 : (q11EdgeS004G005082F00LogP2 * (q11EdgeS004G005082F00LogY ^ 2)) = N3.frac (2959514030289302001361716620988416597072043344771145807239696089) (101879780838453170937775490953803957538795855596034241718059718320377941721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101879780838453170937775490953803957538795855596034241718059718320377941721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101879780838453170937775490953803957538795855596034241718059718320377941721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2959514030289302001361716620988416597072043344771145807239696089 : Int) * 101879780838453170937775490953803957538795855596034241718059718320377941721 = (2959514030289302001361716620988416597072043344771145807239696089 : Int) * 101879780838453170937775490953803957538795855596034241718059718320377941721 := rfl
  have hBridge19 : (q11EdgeS004G005082F00LogP2 * (q11EdgeS004G005082F00LogY ^ 2)) = q11EdgeS004G005082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 2 q11EdgeS004G005082F00LogP2 q11EdgeS004G005082F00LogP3 q11EdgeS004G005082F00LogP2_exact hBridge19
theorem q11EdgeS004G005082F00LogP4_exact : (q11EdgeS004G005082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F00LogP4 := by
  have hBridge1 : q11EdgeS004G005082F00LogP4 = N3.frac (4249069854424870139055564464401657940131012089216968883387798398904123540296828299681) (475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161) := rfl
  have hBridge2 : q11EdgeS004G005082F00LogP3 = N3.frac (2959514030289302001361716620988416597072043344771145807239696089) (101879780838453170937775490953803957538795855596034241718059718320377941721) := rfl
  have hBridge3 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt4 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge8 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge10 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge9.trans hBridge8
  have hInt11 : (101879780838453170937775490953803957538795855596034241718059718320377941721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2959514030289302001361716620988416597072043344771145807239696089 : Int) * (1435732289469670097929 : Int) * (475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161 : Int) = (4249069854424870139055564464401657940131012089216968883387798398904123540296828299681 : Int) * 101879780838453170937775490953803957538795855596034241718059718320377941721 * 4670492374548185014469641 := rfl
  have hBridge15 : (q11EdgeS004G005082F00LogP3 * (q11EdgeS004G005082F00LogY ^ 2)) = N3.frac (4249069854424870139055564464401657940131012089216968883387798398904123540296828299681) (475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4249069854424870139055564464401657940131012089216968883387798398904123540296828299681 : Int) * 475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161 = (4249069854424870139055564464401657940131012089216968883387798398904123540296828299681 : Int) * 475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161 := rfl
  have hBridge19 : (q11EdgeS004G005082F00LogP3 * (q11EdgeS004G005082F00LogY ^ 2)) = q11EdgeS004G005082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 3 q11EdgeS004G005082F00LogP3 q11EdgeS004G005082F00LogP4 q11EdgeS004G005082F00LogP3_exact hBridge19
theorem q11EdgeS004G005082F00LogP5_exact : (q11EdgeS004G005082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F00LogP5 := by
  have hBridge1 : q11EdgeS004G005082F00LogP5 = N3.frac (6100526790209976637908884398845786179347222065869443819620554530318445437346158143594105625048273829460649) (2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201) := rfl
  have hBridge2 : q11EdgeS004G005082F00LogP4 = N3.frac (4249069854424870139055564464401657940131012089216968883387798398904123540296828299681) (475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161) := rfl
  have hBridge3 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt4 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge8 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge10 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge9.trans hBridge8
  have hInt11 : (475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4249069854424870139055564464401657940131012089216968883387798398904123540296828299681 : Int) * (1435732289469670097929 : Int) * (2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201 : Int) = (6100526790209976637908884398845786179347222065869443819620554530318445437346158143594105625048273829460649 : Int) * 475828739526635829954090164425468206265721567867778806652602206050584333660750658293318186021792161 * 4670492374548185014469641 := rfl
  have hBridge15 : (q11EdgeS004G005082F00LogP4 * (q11EdgeS004G005082F00LogY ^ 2)) = N3.frac (6100526790209976637908884398845786179347222065869443819620554530318445437346158143594105625048273829460649) (2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6100526790209976637908884398845786179347222065869443819620554530318445437346158143594105625048273829460649 : Int) * 2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201 = (6100526790209976637908884398845786179347222065869443819620554530318445437346158143594105625048273829460649 : Int) * 2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201 := rfl
  have hBridge19 : (q11EdgeS004G005082F00LogP4 * (q11EdgeS004G005082F00LogY ^ 2)) = q11EdgeS004G005082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 4 q11EdgeS004G005082F00LogP4 q11EdgeS004G005082F00LogP5 q11EdgeS004G005082F00LogP4_exact hBridge19
theorem q11EdgeS004G005082F00LogP6_exact : (q11EdgeS004G005082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F00LogP6 := by
  have hBridge1 : q11EdgeS004G005082F00LogP6 = N3.frac (8758723295479227563957854537390717458663792351845049895271733234553371224558554584971769285132098353613925749030751861081895921) (10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841) := rfl
  have hBridge2 : q11EdgeS004G005082F00LogP5 = N3.frac (6100526790209976637908884398845786179347222065869443819620554530318445437346158143594105625048273829460649) (2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201) := rfl
  have hBridge3 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hInt4 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge8 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge10 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge9.trans hBridge8
  have hInt11 : (2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6100526790209976637908884398845786179347222065869443819620554530318445437346158143594105625048273829460649 : Int) * (1435732289469670097929 : Int) * (10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841 : Int) = (8758723295479227563957854537390717458663792351845049895271733234553371224558554584971769285132098353613925749030751861081895921 : Int) * 2222354499550027198138218783933868662701818049853055136050339088743582328601812662982224190882094131585823200284335746284201 * 4670492374548185014469641 := rfl
  have hBridge15 : (q11EdgeS004G005082F00LogP5 * (q11EdgeS004G005082F00LogY ^ 2)) = N3.frac (8758723295479227563957854537390717458663792351845049895271733234553371224558554584971769285132098353613925749030751861081895921) (10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8758723295479227563957854537390717458663792351845049895271733234553371224558554584971769285132098353613925749030751861081895921 : Int) * 10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841 = (8758723295479227563957854537390717458663792351845049895271733234553371224558554584971769285132098353613925749030751861081895921 : Int) * 10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841 := rfl
  have hBridge19 : (q11EdgeS004G005082F00LogP5 * (q11EdgeS004G005082F00LogY ^ 2)) = q11EdgeS004G005082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00LogY ^ 2) 5 q11EdgeS004G005082F00LogP5 q11EdgeS004G005082F00LogP6 q11EdgeS004G005082F00LogP5_exact hBridge19
def q11EdgeS004G005082F00LogPositive : QI := ⟨((2247810802099 : Rat) / 1099511627776), ((2247810802101 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082F00LogPositive_exact : logPos q11EdgeS004G005082F00LogArgument q11EdgeS004G005082F00LogK = q11EdgeS004G005082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082F00LogArgument q11EdgeS004G005082F00LogK q11EdgeS004G005082F00LogDown q11EdgeS004G005082F00LogUp q11EdgeS004G005082F00LogY q11EdgeS004G005082F00LogH0 q11EdgeS004G005082F00LogP6 q11EdgeS004G005082F00LogPositive
    q11EdgeS004G005082F00LogDown_exact q11EdgeS004G005082F00LogUp_exact q11EdgeS004G005082F00LogY_exact q11EdgeS004G005082F00LogH0_exact q11EdgeS004G005082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F00LogDown = N3.frac (1061620569603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082F00LogUp = N3.frac (265405142401) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G005082F00LogY = N3.frac (-37891058173) (2161132197379) := rfl
  have hBridge7 : q11EdgeS004G005082F00LogH0 = N3.frac (7701247539409913119398236615869458621253974831407963261288984759646839562895371676201359016920062929226424838366676133007736908) (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465) := rfl
  have hBridge8 : q11EdgeS004G005082F00LogP6 = N3.frac (8758723295479227563957854537390717458663792351845049895271733234553371224558554584971769285132098353613925749030751861081895921) (10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1061620569603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061620569602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2161132197379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2161132197378 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-37891058173 : Int) * 1 < (0 : Int) * 2161132197379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37891058172 rfl
  have hBridge16 : q11EdgeS004G005082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082F00LogY) = N3.frac (37891058173) (2161132197379) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37891058173) (2161132197379))
  have hInt18 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-37891058173 : Int) * (7701247539409913119398236615869458621253974831407963261288984759646839562895371676201359016920062929226424838366676133007736908 : Int) * (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 : Int) = (-291808418520454128099994478365528311591950734544357003428947720491888820813266420495402214171776195742139245439363847660446844640107149084 : Int) * 2161132197379 * 7700458340940844241548928086330854916261799542740836046414424942496512768605280877233406821406456165944877388985223360874756465 := rfl
  have hBridge22 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0) = N3.frac (-291808418520454128099994478365528311591950734544357003428947720491888820813266420495402214171776195742139245439363847660446844640107149084) (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-291808418520454128099994478365528311591950734544357003428947720491888820813266420495402214171776195742139245439363847660446844640107149084 : Int) * (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 : Int) = (-583616837040908256199988956731056623183901469088714006857895440983777641626532840990804428343552391484278490878727695320893689280214298168 : Int) * 1 * 16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) = N3.frac (-583616837040908256199988956731056623183901469088714006857895440983777641626532840990804428343552391484278490878727695320893689280214298168) (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22431449477456264385716721025628383236263412947379851246878371703248095438048551175112693613181794645241886588027110181443169990451814345386446728030510110134739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37891058173 : Int) * (8758723295479227563957854537390717458663792351845049895271733234553371224558554584971769285132098353613925749030751861081895921 : Int) * (22431449477456264385716721025628383236263412947379851246878371703248095438048551175112693613181794645241886588027110181443169990451814345386446728030510110134739 : Int) = (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333 : Int) * 2161132197379 * 10379489743691249893889641271141641870833101413617089251628735452540576212393393346226472204542312725407213978543014637977450595845414897384472441841 := rfl
  have hBridge32 : ((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) = N3.frac (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333) (22431449477456264385716721025628383236263412947379851246878371703248095438048551175112693613181794645241886588027110181443169990451814345386446728030510110134739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2161132197379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-37891058173 : Int) * (-37891058173 : Int) * (4670492374548185014469641 : Int) = (1435732289469670097929 : Int) * 2161132197379 * 2161132197379 := rfl
  have hBridge37 : (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) = N3.frac (1435732289469670097929) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082F00LogY ^ 2) = (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogY) := pow_two q11EdgeS004G005082F00LogY
  have hBridge39 : (q11EdgeS004G005082F00LogY ^ 2) = N3.frac (1435732289469670097929) (4670492374548185014469641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4670492374548185014469641 - (1435732289469670097929 : Int) * 1) * (4670492374548185014469641 : Int) = (4669056642258715344371712 : Int) * 1 * 4670492374548185014469641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2)) = N3.frac (4669056642258715344371712) (4670492374548185014469641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22431449477456264385716721025628383236263412947379851246878371703248095438048551175112693613181794645241886588027110181443169990451814345386446728030510110134739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4670492374548185014469641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22424553939741676633133268610387687920101436530726957075537191292786576337239639417387213555827829697898885341132126720237695897435356167158961214057037533544448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4669056642258715344371712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333 : Int) * 4670492374548185014469641 * (22424553939741676633133268610387687920101436530726957075537191292786576337239639417387213555827829697898885341132126720237695897435356167158961214057037533544448 : Int) = (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333 : Int) * 22431449477456264385716721025628383236263412947379851246878371703248095438048551175112693613181794645241886588027110181443169990451814345386446728030510110134739 * (4669056642258715344371712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))) = N3.frac (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333) (22424553939741676633133268610387687920101436530726957075537191292786576337239639417387213555827829697898885341132126720237695897435356167158961214057037533544448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22424553939741676633133268610387687920101436530726957075537191292786576337239639417387213555827829697898885341132126720237695897435356167158961214057037533544448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333 : Int) * (11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224 : Int) = (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333 : Int) * 1 * 22424553939741676633133268610387687920101436530726957075537191292786576337239639417387213555827829697898885341132126720237695897435356167158961214057037533544448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2)))) = N3.frac (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333) (11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G005082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G005082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G005082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((265405142401 : Int) * 1099511627776 - (1061620569603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G005082F00LogUp - q11EdgeS004G005082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1061620569603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1061620569603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1061620569603 : Int) = (1 : Int) * 1099511627776 * (1061620569603 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082F00LogUp - q11EdgeS004G005082F00LogDown) / q11EdgeS004G005082F00LogDown) = N3.frac (1) (1061620569603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11891808907438767911510066687326804200053792099627931782481843867386820784899808781947764764454152112522136165751885381944232672882385846220661249878732025364480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-583616837040908256199988956731056623183901469088714006857895440983777641626532840990804428343552391484278490878727695320893689280214298168 : Int) * 11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224 - (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333 : Int) * 16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235) * (11891808907438767911510066687326804200053792099627931782481843867386820784899808781947764764454152112522136165751885381944232672882385846220661249878732025364480 : Int) = (-417040108588900359703346178711961842733330051931099147843142295277783447366414897365540416290358198872996660577974872473495711844330704955630318887677337298759 : Int) * 16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 * 11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) = N3.frac (-417040108588900359703346178711961842733330051931099147843142295277783447366414897365540416290358198872996660577974872473495711844330704955630318887677337298759) (11891808907438767911510066687326804200053792099627931782481843867386820784899808781947764764454152112522136165751885381944232672882385846220661249878732025364480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11891808907438767911510066687326804200053792099627931782481843867386820784899808781947764764454152112522136165751885381944232672882385846220661249878732025364480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1134091273063542166853911083920174045567874155009072473762688051928217009057980421252037502713599406482900253844440973467276828087080559370103955257294848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-417040108588900359703346178711961842733330051931099147843142295277783447366414897365540416290358198872996660577974872473495711844330704955630318887677337298759 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 11891808907438767911510066687326804200053792099627931782481843867386820784899808781947764764454152112522136165751885381944232672882385846220661249878732025364480) * (1134091273063542166853911083920174045567874155009072473762688051928217009057980421252037502713599406482900253844440973467276828087080559370103955257294848000000000000000000000 : Int) = (2318504461217649125721039147630772768701699274611447153162661094275790801507515340877475207740740414073535769967326748928198246717851803317162528430185950244668963004133466473 : Int) * 11891808907438767911510066687326804200053792099627931782481843867386820784899808781947764764454152112522136165751885381944232672882385846220661249878732025364480 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) + ((q11EdgeS004G005082F00LogK : Rat) * L2.lo)) = N3.frac (2318504461217649125721039147630772768701699274611447153162661094275790801507515340877475207740740414073535769967326748928198246717851803317162528430185950244668963004133466473) (1134091273063542166853911083920174045567874155009072473762688051928217009057980421252037502713599406482900253844440973467276828087080559370103955257294848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-583616837040908256199988956731056623183901469088714006857895440983777641626532840990804428343552391484278490878727695320893689280214298168 : Int) * 11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224 + (331877293910213679539032144396543678856436478852553269463828801632999242743012438023961181545674962706342785339426817134182133059742412333 : Int) * 16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235) * (392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840 : Int) = (-13762323583433711870187192486921025852632159463618513821303745190647175034229223596948523790589809692147212516364973544235914495889153386336407773979170161995737 : Int) * 16641708455182935473990013605754249898788507886240320433303177010060154357660661627318921218212382429205696339446367892848385934816936305235 * 11212276969870838316566634305193843960050718265363478537768595646393288168619819708693606777913914848949442670566063360118847948717678083579480607028518766772224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) = N3.frac (-13762323583433711870187192486921025852632159463618513821303745190647175034229223596948523790589809692147212516364973544235914495889153386336407773979170161995737) (392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061620569603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13762323583433711870187192486921025852632159463618513821303745190647175034229223596948523790589809692147212516364973544235914495889153386336407773979170161995737 : Int) * 1061620569603 + (1 : Int) * 392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840) * (392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840 : Int) = (-13762323583064060315590590229812647388607285879245850476730769276458386957565718525322881492381838618625576122392953821712354079717099407177522257422761151082457 : Int) * 392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840 * 1061620569603 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) + ((q11EdgeS004G005082F00LogUp - q11EdgeS004G005082F00LogDown) / q11EdgeS004G005082F00LogDown)) = N3.frac (-13762323583064060315590590229812647388607285879245850476730769276458386957565718525322881492381838618625576122392953821712354079717099407177522257422761151082457) (392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (37425012011096891506179065769365743503739847115299391634168705713631161298913353901317237589548780413935708376866552124420135326873658459213430523490729984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13762323583064060315590590229812647388607285879245850476730769276458386957565718525322881492381838618625576122392953821712354079717099407177522257422761151082457 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840) * (37425012011096891506179065769365743503739847115299391634168705713631161298913353901317237589548780413935708376866552124420135326873658459213430523490729984000000000000000000000 : Int) = (76510647220217673868272624653561271959352741104723625406508076033660036579218037570540548690361984992475018573095021280938820787352871650615002859705492587718129759366544552311 : Int) * 392429693945479341079832200681784538601775139287721748821900847623765085901693689804276237226987019713230493469812217604159678205118732925281821245998156837027840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) + ((q11EdgeS004G005082F00LogUp - q11EdgeS004G005082F00LogDown) / q11EdgeS004G005082F00LogDown)) + ((q11EdgeS004G005082F00LogK : Rat) * L2.hi)) = N3.frac (76510647220217673868272624653561271959352741104723625406508076033660036579218037570540548690361984992475018573095021280938820787352871650615002859705492587718129759366544552311) (37425012011096891506179065769365743503739847115299391634168705713631161298913353901317237589548780413935708376866552124420135326873658459213430523490729984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1134091273063542166853911083920174045567874155009072473762688051928217009057980421252037502713599406482900253844440973467276828087080559370103955257294848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2247810802099 : Int) * 1134091273063542166853911083920174045567874155009072473762688051928217009057980421252037502713599406482900253844440973467276828087080559370103955257294848000000000000000000000 ≤ (2318504461217649125721039147630772768701699274611447153162661094275790801507515340877475207740740414073535769967326748928198246717851803317162528430185950244668963004133466473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898502171564657999897618088374735288035633426348723687910901333622188053903953023420477107763213278653355107569413523877401686247406163913291924061031026940710738085751554048 rfl
  have hInt115 : (2318504461217649125721039147630772768701699274611447153162661094275790801507515340877475207740740414073535769967326748928198246717851803317162528430185950244668963004133466473 : Int) * 1099511627776 < ((2247810802099 : Int)+1) * 1134091273063542166853911083920174045567874155009072473762688051928217009057980421252037502713599406482900253844440973467276828087080559370103955257294848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235589101498884166956292995545438757532240728660348785851786718306028955154027397831560394950386127829545146275027449589875141839674395456812031196263821059289261914248445951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) + ((q11EdgeS004G005082F00LogK : Rat) * L2.lo))) = N3.frac (2247810802099) 1099511627776 := root129_rdn_cert (2247810802099 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (37425012011096891506179065769365743503739847115299391634168705713631161298913353901317237589548780413935708376866552124420135326873658459213430523490729984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2247810802101 : Int)-1) * 37425012011096891506179065769365743503739847115299391634168705713631161298913353901317237589548780413935708376866552124420135326873658459213430523490729984000000000000000000000 < (76510647220217673868272624653561271959352741104723625406508076033660036579218037570540548690361984992475018573095021280938820787352871650615002859705492587718129759366544552311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30986334627689200910356693976627185449681162470976226983407003350823371084299042032176442421096117883446071472120058881877956109714345661360457840303150787496583347892792590335 rfl
  have hInt119 : (76510647220217673868272624653561271959352741104723625406508076033660036579218037570540548690361984992475018573095021280938820787352871650615002859705492587718129759366544552311 : Int) * 1099511627776 ≤ (2247810802101 : Int) * 37425012011096891506179065769365743503739847115299391634168705713631161298913353901317237589548780413935708376866552124420135326873658459213430523490729984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6438677383407690595822371792738558054058684644323164650761702362807790214614311869140795168452662530489636904746493242542179217159312797852972683187579196503416652107207409664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) + ((q11EdgeS004G005082F00LogUp - q11EdgeS004G005082F00LogDown) / q11EdgeS004G005082F00LogDown)) + ((q11EdgeS004G005082F00LogK : Rat) * L2.hi))) = N3.frac (2247810802101) 1099511627776 := root129_rup_cert (2247810802101 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082F00LogPositive.lo = N3.frac (2247810802099) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G005082F00LogPositive.hi = N3.frac (2247810802101) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2247810802099 : Int) * 1099511627776 = (2247810802099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) + ((q11EdgeS004G005082F00LogK : Rat) * L2.lo))) = q11EdgeS004G005082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2247810802101 : Int) * 1099511627776 = (2247810802101 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082F00LogY * q11EdgeS004G005082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F00LogY) * q11EdgeS004G005082F00LogP6) / ((1 : Rat) - (q11EdgeS004G005082F00LogY ^ 2))))) + ((q11EdgeS004G005082F00LogUp - q11EdgeS004G005082F00LogDown) / q11EdgeS004G005082F00LogDown)) + ((q11EdgeS004G005082F00LogK : Rat) * L2.hi))) = q11EdgeS004G005082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082F00LogValue : QI := ⟨((2247810802099 : Rat) / 1099511627776), ((2247810802101 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082F00LogValue_exact : logI q11EdgeS004G005082F00LogArgument = q11EdgeS004G005082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082F00LogArgument q11EdgeS004G005082F00LogK q11EdgeS004G005082F00LogPositive q11EdgeS004G005082F00LogValue q11EdgeS004G005082F00LogK_exact q11EdgeS004G005082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F00LogArgument = N3.frac (361841997407302601960364361504178972722681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (361841997407302601960364361504178972722681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361841997407302601960364361504178972722680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F00LogPositive.lo = N3.frac (2247810802099) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G005082F00LogPositive.hi = N3.frac (2247810802101) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G005082F00LogValue.lo = N3.frac (2247810802099) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G005082F00LogValue.hi = N3.frac (2247810802101) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2247810802099 : Int) * 1099511627776 = (2247810802099 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G005082F00LogPositive.lo = q11EdgeS004G005082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2247810802101 : Int) * 1099511627776 = (2247810802101 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G005082F00LogPositive.hi = q11EdgeS004G005082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082F00AtanMagnitude : Rat := ((587029355413564790709 : Rat) / 131295595090000000000)
def q11EdgeS004G005082F00AtanReduced : Rat := ((131295595090000000000 : Rat) / 587029355413564790709)
def q11EdgeS004G005082F00AtanRatio : Rat := ((-61846975053564790709 : Rat) / 2479413016744259162836)
def q11EdgeS004G005082F00AtanDown : Rat := ((-27426438337 : Rat) / 1099511627776)
def q11EdgeS004G005082F00AtanUp : Rat := ((-428538099 : Rat) / 17179869184)
def q11EdgeS004G005082F00AtanIndex : Nat := 1
theorem q11EdgeS004G005082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082F00AtanArgument = q11EdgeS004G005082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082F00AtanArgument = N3.frac (587029355413564790709) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (587029355413564790709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587029355413564790709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082F00AtanMagnitude = N3.frac (587029355413564790709) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (587029355413564790709 : Int) * 131295595090000000000 = (587029355413564790709 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082F00AtanArgument = q11EdgeS004G005082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082F00AtanMagnitude = q11EdgeS004G005082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G005082F00AtanMagnitude = N3.frac (587029355413564790709) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (587029355413564790709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455733760323564790708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (587029355413564790709 : Int) = (131295595090000000000 : Int) * 1 * (587029355413564790709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082F00AtanMagnitude) = N3.frac (131295595090000000000) (587029355413564790709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082F00AtanReduced = N3.frac (131295595090000000000) (587029355413564790709) := rfl
  have hInt14 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 587029355413564790709 = (131295595090000000000 : Int) * 587029355413564790709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082F00AtanMagnitude) = q11EdgeS004G005082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082F00AtanIndex_exact : atIdx q11EdgeS004G005082F00AtanReduced = q11EdgeS004G005082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G005082F00AtanReduced = N3.frac (131295595090000000000) (587029355413564790709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (587029355413564790709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587029355413564790708 rfl
  have hInt12 : (1 : Int) * 587029355413564790709 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463335405306435209291 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (587029355413564790709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587029355413564790708 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (131295595090000000000 : Int) * 8 < (3 : Int) * 587029355413564790709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710723305520694372126 rfl
  have hBridge25 : q11EdgeS004G005082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G005082F00AtanIndex]
theorem q11EdgeS004G005082F00AtanRatio_exact : (q11EdgeS004G005082F00AtanReduced - (q11EdgeS004G005082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082F00AtanReduced * ((q11EdgeS004G005082F00AtanIndex : Rat) / 4)) = q11EdgeS004G005082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G005082F00AtanReduced = N3.frac (131295595090000000000) (587029355413564790709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G005082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G005082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2348117421654259162836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 4 - (1 : Int) * 587029355413564790709) * (2348117421654259162836 : Int) = (-61846975053564790709 : Int) * 587029355413564790709 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082F00AtanReduced - ((q11EdgeS004G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-61846975053564790709) (2348117421654259162836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (1 : Int) * (587029355413564790709 : Int) = (32823898772500000000 : Int) * 587029355413564790709 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082F00AtanReduced * ((q11EdgeS004G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (32823898772500000000) (587029355413564790709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 587029355413564790709 + (32823898772500000000 : Int) * 1) * (587029355413564790709 : Int) = (619853254186064790709 : Int) * 1 * 587029355413564790709 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082F00AtanReduced * ((q11EdgeS004G005082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (619853254186064790709) (587029355413564790709) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2348117421654259162836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (587029355413564790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2479413016744259162836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619853254186064790709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-61846975053564790709 : Int) * 587029355413564790709 * (2479413016744259162836 : Int) = (-61846975053564790709 : Int) * 2348117421654259162836 * (619853254186064790709 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082F00AtanReduced - ((q11EdgeS004G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F00AtanReduced * ((q11EdgeS004G005082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-61846975053564790709) (2479413016744259162836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082F00AtanRatio = N3.frac (-61846975053564790709) (2479413016744259162836) := rfl
  have hInt35 : (2479413016744259162836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2479413016744259162836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-61846975053564790709 : Int) * 2479413016744259162836 = (-61846975053564790709 : Int) * 2479413016744259162836 := rfl
  have hBridge38 : ((q11EdgeS004G005082F00AtanReduced - ((q11EdgeS004G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F00AtanReduced * ((q11EdgeS004G005082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082F00AtanDown_exact : rdn q11EdgeS004G005082F00AtanRatio = q11EdgeS004G005082F00AtanDown := by
  have hBridge1 : q11EdgeS004G005082F00AtanRatio = N3.frac (-61846975053564790709) (2479413016744259162836) := rfl
  have hInt2 : 0 < (2479413016744259162836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-27426438337 : Int) * 2479413016744259162836 ≤ (-61846975053564790709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1524884604335444910548 rfl
  have hInt4 : (-61846975053564790709 : Int) * 1099511627776 < ((-27426438337 : Int)+1) * 2479413016744259162836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954528412408814252287 rfl
  have hBridge5 : (rdn q11EdgeS004G005082F00AtanRatio) = N3.frac (-27426438337) 1099511627776 := root129_rdn_cert (-27426438337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27426438337 : Int) * 1099511627776 = (-27426438337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082F00AtanRatio) = q11EdgeS004G005082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082F00AtanUp_exact : rup q11EdgeS004G005082F00AtanRatio = q11EdgeS004G005082F00AtanUp := by
  have hBridge1 : q11EdgeS004G005082F00AtanRatio = N3.frac (-61846975053564790709) (2479413016744259162836) := rfl
  have hInt2 : 0 < (2479413016744259162836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-27426438336 : Int)-1) * 2479413016744259162836 < (-61846975053564790709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1524884604335444910547 rfl
  have hInt4 : (-61846975053564790709 : Int) * 1099511627776 ≤ (-27426438336 : Int) * 2479413016744259162836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954528412408814252288 rfl
  have hBridge5 : (rup q11EdgeS004G005082F00AtanRatio) = N3.frac (-27426438336) 1099511627776 := root129_rup_cert (-27426438336 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F00AtanUp = N3.frac (-428538099) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-27426438336 : Int) * 17179869184 = (-428538099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082F00AtanRatio) = q11EdgeS004G005082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082F00AtanH0 : Rat := ((8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G005082F00AtanH1 : Rat := ((2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G005082F00AtanH2 : Rat := ((1223881098164992087344668916237161276910389031258346584596266237108464627013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G005082F00AtanH3 : Rat := ((144618676598072668604172708890071954425622907612479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G005082F00AtanH4 : Rat := ((13291414130082241551837815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G005082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F00AtanP1 : Rat := ((752209519853263325569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082F00AtanP2 : Rat := ((565819161757876953141254085383069289173761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082F00AtanP3 : Rat := ((425614559989668557015758311641191122654231844199715239155195009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082F00AtanP4 : Rat := ((320151323812386525109618878261211898288125162440221177474888112435460526482050885121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082F00AtanP5 : Rat := ((240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082F00AtanP6 : Rat := ((181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082F00AtanH6_exact : hsum (-q11EdgeS004G005082F00AtanDown ^ 2) 6 0 = q11EdgeS004G005082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge8 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (-752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082F00AtanH5_exact : hsum (-q11EdgeS004G005082F00AtanDown ^ 2) 5 1 = q11EdgeS004G005082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge8 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (-752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-752209519853263325569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH6)) = q11EdgeS004G005082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F00AtanDown ^ 2) 5 0 q11EdgeS004G005082F00AtanH6 q11EdgeS004G005082F00AtanH5 q11EdgeS004G005082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0062acfe9e0167d8 : q11EdgeS004G005082F00AtanH4 = N3.frac (13291414130082241551837815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanH4_exact : hsum (-q11EdgeS004G005082F00AtanDown ^ 2) 4 2 = q11EdgeS004G005082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge8 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (-752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F00AtanH4 = N3.frac (13291414130082241551837815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0062acfe9e0167d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-752209519853263325569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-752209519853263325569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH5) = N3.frac (-752209519853263325569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-752209519853263325569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291414130082241551837815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH5)) = N3.frac (13291414130082241551837815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291414130082241551837815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291414130082241551837815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH5)) = q11EdgeS004G005082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F00AtanDown ^ 2) 4 1 q11EdgeS004G005082F00AtanH5 q11EdgeS004G005082F00AtanH4 q11EdgeS004G005082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20e13d649b337bb6 : q11EdgeS004G005082F00AtanH3 = N3.frac (144618676598072668604172708890071954425622907612479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanH3_exact : hsum (-q11EdgeS004G005082F00AtanDown ^ 2) 3 3 = q11EdgeS004G005082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge8 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (-752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F00AtanH3 = N3.frac (144618676598072668604172708890071954425622907612479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20e13d649b337bb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F00AtanH4 = N3.frac (13291414130082241551837815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0062acfe9e0167d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-752209519853263325569 : Int) * (13291414130082241551837815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9997928240960042570298506977152074330630591735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH4) = N3.frac (-9997928240960042570298506977152074330630591735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9997928240960042570298506977152074330630591735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144618676598072668604172708890071954425622907612479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH4)) = N3.frac (144618676598072668604172708890071954425622907612479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144618676598072668604172708890071954425622907612479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144618676598072668604172708890071954425622907612479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH4)) = q11EdgeS004G005082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F00AtanDown ^ 2) 3 2 q11EdgeS004G005082F00AtanH4 q11EdgeS004G005082F00AtanH3 q11EdgeS004G005082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e93d89c5264c33e : q11EdgeS004G005082F00AtanH2 = N3.frac (1223881098164992087344668916237161276910389031258346584596266237108464627013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanH2_exact : hsum (-q11EdgeS004G005082F00AtanDown ^ 2) 2 4 = q11EdgeS004G005082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge8 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (-752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F00AtanH2 = N3.frac (1223881098164992087344668916237161276910389031258346584596266237108464627013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e93d89c5264c33e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F00AtanH3 = N3.frac (144618676598072668604172708890071954425622907612479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20e13d649b337bb6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-752209519853263325569 : Int) * (144618676598072668604172708890071954425622907612479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-108783545285650611311250355536250911611461855291470676401372077464175551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH3) = N3.frac (-108783545285650611311250355536250911611461855291470676401372077464175551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-108783545285650611311250355536250911611461855291470676401372077464175551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223881098164992087344668916237161276910389031258346584596266237108464627013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH3)) = N3.frac (1223881098164992087344668916237161276910389031258346584596266237108464627013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223881098164992087344668916237161276910389031258346584596266237108464627013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223881098164992087344668916237161276910389031258346584596266237108464627013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH3)) = q11EdgeS004G005082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F00AtanDown ^ 2) 2 3 q11EdgeS004G005082F00AtanH3 q11EdgeS004G005082F00AtanH2 q11EdgeS004G005082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b46137dcdc7116b9 : q11EdgeS004G005082F00AtanH1 = N3.frac (2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanH1_exact : hsum (-q11EdgeS004G005082F00AtanDown ^ 2) 1 5 = q11EdgeS004G005082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge8 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (-752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F00AtanH1 = N3.frac (2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b46137dcdc7116b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F00AtanH2 = N3.frac (1223881098164992087344668916237161276910389031258346584596266237108464627013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e93d89c5264c33e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-752209519853263325569 : Int) * (1223881098164992087344668916237161276910389031258346584596266237108464627013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-920615013208173336581640284599289492221972872342465887551487334972301246609645538951713570995397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH2) = N3.frac (-920615013208173336581640284599289492221972872342465887551487334972301246609645538951713570995397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-920615013208173336581640284599289492221972872342465887551487334972301246609645538951713570995397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH2)) = N3.frac (2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH2)) = q11EdgeS004G005082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F00AtanDown ^ 2) 1 4 q11EdgeS004G005082F00AtanH2 q11EdgeS004G005082F00AtanH1 q11EdgeS004G005082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2865ec5102cbe5a5 : q11EdgeS004G005082F00AtanH0 = N3.frac (8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanH0_exact : hsum (-q11EdgeS004G005082F00AtanDown ^ 2) 0 6 = q11EdgeS004G005082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge8 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (-752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F00AtanH0 = N3.frac (8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2865ec5102cbe5a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F00AtanH1 = N3.frac (2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b46137dcdc7116b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-752209519853263325569 : Int) * (2466144411475442971829668430341233402873901750449591483401281569699691482030030189737569496840749883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1855057303644751620020866236037255453334083888160357013022963263551847279624713371168221650268599093344328561364327658427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH1) = N3.frac (-1855057303644751620020866236037255453334083888160357013022963263551847279624713371168221650268599093344328561364327658427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1855057303644751620020866236037255453334083888160357013022963263551847279624713371168221650268599093344328561364327658427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH1)) = N3.frac (8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F00AtanDown ^ 2)) * q11EdgeS004G005082F00AtanH1)) = q11EdgeS004G005082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F00AtanDown ^ 2) 0 5 q11EdgeS004G005082F00AtanH1 q11EdgeS004G005082F00AtanH0 q11EdgeS004G005082F00AtanH1_exact hBridge33
theorem q11EdgeS004G005082F00AtanP0_exact : (q11EdgeS004G005082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f884e51be872970 : q11EdgeS004G005082F00AtanP1 = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanP1_exact : (q11EdgeS004G005082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G005082F00AtanP1 = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f884e51be872970
  have hBridge2 : q11EdgeS004G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge10 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (752209519853263325569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F00AtanP0 * (q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (752209519853263325569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (752209519853263325569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F00AtanP0 * (q11EdgeS004G005082F00AtanDown ^ 2)) = q11EdgeS004G005082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00AtanDown ^ 2) 0 q11EdgeS004G005082F00AtanP0 q11EdgeS004G005082F00AtanP1 q11EdgeS004G005082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8432a144cb9aa181 : q11EdgeS004G005082F00AtanP2 = N3.frac (565819161757876953141254085383069289173761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanP2_exact : (q11EdgeS004G005082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G005082F00AtanP2 = N3.frac (565819161757876953141254085383069289173761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8432a144cb9aa181
  have hBridge2 : q11EdgeS004G005082F00AtanP1 = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f884e51be872970
  have hBridge3 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge10 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (752209519853263325569 : Int) * (752209519853263325569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (565819161757876953141254085383069289173761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F00AtanP1 * (q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (565819161757876953141254085383069289173761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (565819161757876953141254085383069289173761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (565819161757876953141254085383069289173761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F00AtanP1 * (q11EdgeS004G005082F00AtanDown ^ 2)) = q11EdgeS004G005082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00AtanDown ^ 2) 1 q11EdgeS004G005082F00AtanP1 q11EdgeS004G005082F00AtanP2 q11EdgeS004G005082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fee8c9c5dd8f95c2 : q11EdgeS004G005082F00AtanP3 = N3.frac (425614559989668557015758311641191122654231844199715239155195009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanP3_exact : (q11EdgeS004G005082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G005082F00AtanP3 = N3.frac (425614559989668557015758311641191122654231844199715239155195009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fee8c9c5dd8f95c2
  have hBridge2 : q11EdgeS004G005082F00AtanP2 = N3.frac (565819161757876953141254085383069289173761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8432a144cb9aa181
  have hBridge3 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge10 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (565819161757876953141254085383069289173761 : Int) * (752209519853263325569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (425614559989668557015758311641191122654231844199715239155195009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F00AtanP2 * (q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (425614559989668557015758311641191122654231844199715239155195009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425614559989668557015758311641191122654231844199715239155195009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (425614559989668557015758311641191122654231844199715239155195009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F00AtanP2 * (q11EdgeS004G005082F00AtanDown ^ 2)) = q11EdgeS004G005082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00AtanDown ^ 2) 2 q11EdgeS004G005082F00AtanP2 q11EdgeS004G005082F00AtanP3 q11EdgeS004G005082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f27ca578be4b6528 : q11EdgeS004G005082F00AtanP4 = N3.frac (320151323812386525109618878261211898288125162440221177474888112435460526482050885121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanP4_exact : (q11EdgeS004G005082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G005082F00AtanP4 = N3.frac (320151323812386525109618878261211898288125162440221177474888112435460526482050885121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f27ca578be4b6528
  have hBridge2 : q11EdgeS004G005082F00AtanP3 = N3.frac (425614559989668557015758311641191122654231844199715239155195009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fee8c9c5dd8f95c2
  have hBridge3 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge10 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (425614559989668557015758311641191122654231844199715239155195009 : Int) * (752209519853263325569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (320151323812386525109618878261211898288125162440221177474888112435460526482050885121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F00AtanP3 * (q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (320151323812386525109618878261211898288125162440221177474888112435460526482050885121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320151323812386525109618878261211898288125162440221177474888112435460526482050885121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (320151323812386525109618878261211898288125162440221177474888112435460526482050885121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F00AtanP3 * (q11EdgeS004G005082F00AtanDown ^ 2)) = q11EdgeS004G005082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00AtanDown ^ 2) 3 q11EdgeS004G005082F00AtanP3 q11EdgeS004G005082F00AtanP4 q11EdgeS004G005082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6debe2c70d38edb : q11EdgeS004G005082F00AtanP5 = N3.frac (240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanP5_exact : (q11EdgeS004G005082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G005082F00AtanP5 = N3.frac (240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6debe2c70d38edb
  have hBridge2 : q11EdgeS004G005082F00AtanP4 = N3.frac (320151323812386525109618878261211898288125162440221177474888112435460526482050885121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f27ca578be4b6528
  have hBridge3 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge10 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320151323812386525109618878261211898288125162440221177474888112435460526482050885121 : Int) * (752209519853263325569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F00AtanP4 * (q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F00AtanP4 * (q11EdgeS004G005082F00AtanDown ^ 2)) = q11EdgeS004G005082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00AtanDown ^ 2) 4 q11EdgeS004G005082F00AtanP4 q11EdgeS004G005082F00AtanP5 q11EdgeS004G005082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1ab54e3a1cd2cef4 : q11EdgeS004G005082F00AtanP6 = N3.frac (181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanP6_exact : (q11EdgeS004G005082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G005082F00AtanP6 = N3.frac (181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ab54e3a1cd2cef4
  have hBridge2 : q11EdgeS004G005082F00AtanP5 = N3.frac (240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6debe2c70d38edb
  have hBridge3 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27426438337 : Int) * (-27426438337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (752209519853263325569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F00AtanDown ^ 2) = (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanDown) := pow_two q11EdgeS004G005082F00AtanDown
  have hBridge10 : (q11EdgeS004G005082F00AtanDown ^ 2) = N3.frac (752209519853263325569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (240820873565301897536262544539663084703692576444472692407850674690019665971416491138493997424824440958849 : Int) * (752209519853263325569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F00AtanP5 * (q11EdgeS004G005082F00AtanDown ^ 2)) = N3.frac (181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F00AtanP5 * (q11EdgeS004G005082F00AtanDown ^ 2)) = q11EdgeS004G005082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F00AtanDown ^ 2) 5 q11EdgeS004G005082F00AtanP5 q11EdgeS004G005082F00AtanP6 q11EdgeS004G005082F00AtanP5_exact hBridge19
def q11EdgeS004G005082F00AtanSeries : QI := ⟨((-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233 : Rat) / (45045 * 2 ^ 520)), ((-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G005082F00AtanShifted : QI := ⟨((3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082F00AtanPositive : QI := ⟨((19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082F00AtanValue : QI := ⟨((1485172689609 : Rat) / 1099511627776), ((1485172689611 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_06df746945d1d240 : q11EdgeS004G005082F00AtanSeries.lo = N3.frac (-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fc5f1dd7c4e5ba9 : q11EdgeS004G005082F00AtanSeries.hi = N3.frac (-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanSeries_exact : atser q11EdgeS004G005082F00AtanRatio = q11EdgeS004G005082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082F00AtanRatio q11EdgeS004G005082F00AtanDown q11EdgeS004G005082F00AtanUp q11EdgeS004G005082F00AtanH0 q11EdgeS004G005082F00AtanP6 q11EdgeS004G005082F00AtanSeries
    q11EdgeS004G005082F00AtanDown_exact q11EdgeS004G005082F00AtanUp_exact q11EdgeS004G005082F00AtanH0_exact q11EdgeS004G005082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F00AtanDown = N3.frac (-27426438337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082F00AtanUp = N3.frac (-428538099) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G005082F00AtanH0 = N3.frac (8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2865ec5102cbe5a5
  have hBridge7 : q11EdgeS004G005082F00AtanP6 = N3.frac (181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1ab54e3a1cd2cef4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27426438337 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27426438336 rfl
  have hBridge11 : q11EdgeS004G005082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-27426438337 : Int) * (8945640770267493511537739064754398889099096488265099114945211707149792163008730026020552927465408986832060162324205736889413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-245347064970694593789737398507882571181377671317815984985238124019554276781124786451333100359774873277835143016659039245299131832626181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanH0) = N3.frac (-245347064970694593789737398507882571181377671317815984985238124019554276781124786451333100359774873277835143016659039245299131832626181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G005082F00AtanDown) = N3.frac (27426438337) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27426438337) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27426438337 : Int) * (181147753675199174880300512465153511892027756328265196915972831224935051810466424948735712313714838586149929652169792818510081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4968237696058915296047841361155032655145695460829626953399091425957989375309657615065338399881871619884949307842122680990932168759375297 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G005082F00AtanDown) * q11EdgeS004G005082F00AtanP6) = N3.frac (4968237696058915296047841361155032655145695460829626953399091425957989375309657615065338399881871619884949307842122680990932168759375297) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4968237696058915296047841361155032655145695460829626953399091425957989375309657615065338399881871619884949307842122680990932168759375297 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4968237696058915296047841361155032655145695460829626953399091425957989375309657615065338399881871619884949307842122680990932168759375297 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G005082F00AtanDown) * q11EdgeS004G005082F00AtanP6) / (13 : Rat)) = N3.frac (4968237696058915296047841361155032655145695460829626953399091425957989375309657615065338399881871619884949307842122680990932168759375297) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-245347064970694593789737398507882571181377671317815984985238124019554276781124786451333100359774873277835143016659039245299131832626181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4968237696058915296047841361155032655145695460829626953399091425957989375309657615065338399881871619884949307842122680990932168759375297 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanH0) - (((-q11EdgeS004G005082F00AtanDown) * q11EdgeS004G005082F00AtanP6) / (13 : Rat))) = N3.frac (-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-245347064970694593789737398507882571181377671317815984985238124019554276781124786451333100359774873277835143016659039245299131832626181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4968237696058915296047841361155032655145695460829626953399091425957989375309657615065338399881871619884949307842122680990932168759375297 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3855883220926628279106250131522044638692054441142058281643352044930990589390922100732646476959861284003737221772439166301535589024784575362642969833183324516023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanH0) + (((-q11EdgeS004G005082F00AtanDown) * q11EdgeS004G005082F00AtanP6) / (13 : Rat))) = N3.frac (-3855883220926628279106250131522044638692054441142058281643352044930990589390922100732646476959861284003737221772439166301535589024784575362642969833183324516023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-428538099 : Int) * 1099511627776 - (-27426438337 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G005082F00AtanUp - q11EdgeS004G005082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3855883220926628279106250131522044638692054441142058281643352044930990589390922100732646476959861284003737221772439166301535589024784575362642969833183324516023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanH0) + (((-q11EdgeS004G005082F00AtanDown) * q11EdgeS004G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F00AtanUp - q11EdgeS004G005082F00AtanDown)) = N3.frac (-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G005082F00AtanSeries.lo = N3.frac (-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06df746945d1d240
  have hBridge53 : q11EdgeS004G005082F00AtanSeries.hi = N3.frac (-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fc5f1dd7c4e5ba9
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanH0) - (((-q11EdgeS004G005082F00AtanDown) * q11EdgeS004G005082F00AtanP6) / (13 : Rat))) = q11EdgeS004G005082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G005082F00AtanDown * q11EdgeS004G005082F00AtanH0) + (((-q11EdgeS004G005082F00AtanDown) * q11EdgeS004G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F00AtanUp - q11EdgeS004G005082F00AtanDown)) = q11EdgeS004G005082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_02cc9e554bf11f58 : q11EdgeS004G005082F00AtanShifted.lo = N3.frac (3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acd83f783194d269 : q11EdgeS004G005082F00AtanShifted.hi = N3.frac (3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanShifted_exact : atanS q11EdgeS004G005082F00AtanReduced = q11EdgeS004G005082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082F00AtanReduced q11EdgeS004G005082F00AtanRatio q11EdgeS004G005082F00AtanIndex q11EdgeS004G005082F00AtanSeries q11EdgeS004G005082F00AtanShifted
    q11EdgeS004G005082F00AtanIndex_exact q11EdgeS004G005082F00AtanRatio_exact q11EdgeS004G005082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082F00AtanSeries.lo = N3.frac (-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06df746945d1d240
  have hBridge9 : q11EdgeS004G005082F00AtanSeries.hi = N3.frac (-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fc5f1dd7c4e5ba9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3855883220926628279140680018755732921693665981774862657943511714474539904177977804314535343330757211276140016883620536627338287728130485541910129762685795324233 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G005082F00AtanSeries.lo) = N3.frac (3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3855883220786009115657266261459460591476021264899612678307008419440539864144597230757510134601542095591242225931544762189171827696459121298169429021561483538103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G005082F00AtanSeries.hi) = N3.frac (3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082F00AtanShifted.lo = N3.frac (3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02cc9e554bf11f58
  have hBridge21 : q11EdgeS004G005082F00AtanShifted.hi = N3.frac (3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acd83f783194d269
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G005082F00AtanSeries.lo) = q11EdgeS004G005082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G005082F00AtanSeries.hi) = q11EdgeS004G005082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0c3d278aed6c5094 : q11EdgeS004G005082F00AtanPositive.lo = N3.frac (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_911d58a98f53fe62 : q11EdgeS004G005082F00AtanPositive.hi = N3.frac (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F00AtanPositive_exact : atanP q11EdgeS004G005082F00AtanMagnitude = q11EdgeS004G005082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082F00AtanMagnitude q11EdgeS004G005082F00AtanReduced q11EdgeS004G005082F00AtanShifted q11EdgeS004G005082F00AtanPositive
    q11EdgeS004G005082F00AtanReduced_exact q11EdgeS004G005082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F00AtanMagnitude = N3.frac (587029355413564790709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (587029355413564790709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455733760323564790708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082F00AtanShifted.lo = N3.frac (3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02cc9e554bf11f58
  have hBridge24 : q11EdgeS004G005082F00AtanShifted.hi = N3.frac (3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acd83f783194d269
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3244481766939957296788362875941909182607023468860673688326662889128971278733578461101507590997172338385996498303444793241409675076742561940407183077181219114505208855487223033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F00AtanShifted.hi) = N3.frac (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3244481766926546808298006567205407904222909733817160262775400509661106743192086553974505065531649330749663176735368564635460390296402308158704868634492129529518770380415003399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F00AtanShifted.lo) = N3.frac (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082F00AtanPositive.lo = N3.frac (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c3d278aed6c5094
  have hBridge46 : q11EdgeS004G005082F00AtanPositive.hi = N3.frac (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_911d58a98f53fe62
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F00AtanShifted.hi) = q11EdgeS004G005082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F00AtanShifted.lo) = q11EdgeS004G005082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082F00AtanValue_exact : atanI q11EdgeS004G005082F00AtanArgument = q11EdgeS004G005082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082F00AtanArgument q11EdgeS004G005082F00AtanMagnitude q11EdgeS004G005082F00AtanPositive q11EdgeS004G005082F00AtanValue
    q11EdgeS004G005082F00AtanMagnitude_exact q11EdgeS004G005082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F00AtanArgument = N3.frac (587029355413564790709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (587029355413564790709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587029355413564790709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F00AtanPositive.lo = N3.frac (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c3d278aed6c5094
  have hBridge10 : q11EdgeS004G005082F00AtanPositive.hi = N3.frac (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_911d58a98f53fe62
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1485172689609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1956066639854913332089283186617487380723464670731398665855197921664720415220416504643301985084135462223858944295992529884212481932400101012066966080773750472957197164899991552 rfl
  have hInt13 : (19916891211520539633184605751923489274322409345071252869561119437543645875451123191507098356702715013100680327694408301168819540382989533466696588901433725028979710876658789127 : Int) * 1099511627776 < ((1485172689609 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12788921353413257721385129802742433000436399425669586678372288045924314270684440027828388145797899813662310124356601809976806650178540651996651386445570441527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G005082F00AtanPositive.lo) = N3.frac (1485172689609) 1099511627776 := root129_rdn_cert (1485172689609 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1485172689611 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1956066756951148925795513085959665627862242425422904979574382005173072029376811838970574595014703905981938251149066544352867876807877402938920057614912243613317128443444330495 rfl
  have hInt17 : (19916891211533950121748687000626331407973895145061565897018181137493515337713752528472046055597762303399372099916894706154199670506592758947703999004677518379009741114362729721 : Int) * 1099511627776 ≤ (1485172689611 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12788921236317022127678899903400254753297621670978080364653103962415962656528044693501115535867331369904230817503527795508151255303063350069798294911431948386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G005082F00AtanPositive.hi) = N3.frac (1485172689611) 1099511627776 := root129_rup_cert (1485172689611 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082F00AtanValue.lo = N3.frac (1485172689609) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082F00AtanValue.hi = N3.frac (1485172689611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1485172689609 : Int) * 1099511627776 = (1485172689609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082F00AtanPositive.lo) = q11EdgeS004G005082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1485172689611 : Int) * 1099511627776 = (1485172689611 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082F00AtanPositive.hi) = q11EdgeS004G005082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082F00 : EV := ⟨⟨((967105173257 : Rat) / 1099511627776), ((483552586631 : Rat) / 549755813888)⟩, ⟨((2247810802099 : Rat) / 2199023255552), ((2247810802101 : Rat) / 2199023255552)⟩, ⟨((1485172689609 : Rat) / 1099511627776), ((1485172689611 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082F00AtU_exact : edge q11EdgeS004G005082F00U q11EdgeS004G005082Y = q11EdgeS004G005082F00 := by
  refine q11Edge082_exact q11EdgeS004G005082F00U q11EdgeS004G005082Y q11EdgeS004G005082F00LogArgument q11EdgeS004G005082F00AtanArgument q11EdgeS004G005082F00LogValue q11EdgeS004G005082F00AtanValue q11EdgeS004G005082F00
    q11EdgeS004G005082F00LogArgument_exact q11EdgeS004G005082F00AtanArgument_exact q11EdgeS004G005082F00LogValue_exact q11EdgeS004G005082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F00U = N3.frac (587029355413564790709) (216436121822655205000) := rfl
  have hBridge5 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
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
  have hInt17 : 0 < (216436121822655205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216436121822655204999 rfl
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (587029355413564790709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587029355413564790709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082F00LogValue.lo = N3.frac (2247810802099) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G005082F00LogValue.hi = N3.frac (2247810802101) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2247810802099 : Int) * (2199023255552 : Int) = (2247810802099 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.lo) = N3.frac (2247810802099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2247810802101 : Int) * (2199023255552 : Int) = (2247810802101 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.hi) = N3.frac (2247810802101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082F00AtanValue.lo = N3.frac (1485172689609) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082F00AtanValue.hi = N3.frac (1485172689611) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2247810802099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (48787546547 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.lo) - (1 : Rat)) = N3.frac (48787546547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (587029355413564790709 : Int) * (48787546547 : Int) * (475948065229504520887897948160000 : Int) = (28639722001694698661915650631823 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.lo) - (1 : Rat))) = N3.frac (28639722001694698661915650631823) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1485172689609 : Int) * (371834425960550406943670272 : Int) = (304682237646296116280953125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082F00AtanValue.lo) = N3.frac (304682237646296116280953125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((28639722001694698661915650631823 : Int) * 371834425960550406943670272 + (304682237646296116280953125 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (418632986188953727501535650631823 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F00AtanValue.lo)) = N3.frac (418632986188953727501535650631823) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2247810802101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (48787546549 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.hi) - (1 : Rat)) = N3.frac (48787546549) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (587029355413564790709 : Int) * (48787546549 : Int) * (475948065229504520887897948160000 : Int) = (28639722002868757372742780213241 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.hi) - (1 : Rat))) = N3.frac (28639722002868757372742780213241) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1485172689611 : Int) * (371834425960550406943670272 : Int) = (304682237646706415015609375 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082F00AtanValue.hi) = N3.frac (304682237646706415015609375) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((28639722002868757372742780213241 : Int) * 371834425960550406943670272 + (304682237646706415015609375 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (418632986190652968592722780213241 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F00AtanValue.hi)) = N3.frac (418632986190652968592722780213241) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (967105173257 : Int) * 475948065229504520887897948160000 ≤ (418632986188953727501535650631823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230332494000880136079345239195648 rfl
  have hInt80 : (418632986188953727501535650631823 : Int) * 1099511627776 < ((967105173257 : Int)+1) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245615571228624384808552708964351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F00AtanValue.lo))) = N3.frac (967105173257) 1099511627776 := root129_rdn_cert (967105173257 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((967105173262 : Int)-1) * 475948065229504520887897948160000 < (418632986190652968592722780213241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194875571237889346813700148822015 rfl
  have hInt84 : (418632986190652968592722780213241 : Int) * 1099511627776 ≤ (967105173262 : Int) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281072493991615174074197799337984 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F00AtanValue.hi))) = N3.frac (967105173262) 1099511627776 := root129_rup_cert (967105173262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082F00.g.lo = N3.frac (967105173257) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (967105173257 : Int) * 1099511627776 = (967105173257 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F00AtanValue.lo))) = q11EdgeS004G005082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082F00.g.hi = N3.frac (483552586631) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (967105173262 : Int) * 549755813888 = (483552586631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F00AtanValue.hi))) = q11EdgeS004G005082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082F00.l.lo = N3.frac (2247810802099) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2247810802099 : Int) * 2199023255552 = (2247810802099 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.lo) = q11EdgeS004G005082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082F00.l.hi = N3.frac (2247810802101) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2247810802101 : Int) * 2199023255552 = (2247810802101 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F00LogValue.hi) = q11EdgeS004G005082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082F00.a.lo = N3.frac (1485172689609) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1485172689609 : Int) * 1099511627776 = (1485172689609 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082F00AtanValue.lo = q11EdgeS004G005082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082F00.a.hi = N3.frac (1485172689611) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1485172689611 : Int) * 1099511627776 = (1485172689611 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082F00AtanValue.hi = q11EdgeS004G005082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082F00_exact : edge (q11EdgeS004G005082X + frequencyEdge 0) q11EdgeS004G005082Y = q11EdgeS004G005082F00 := by
  rw [q11EdgeS004G005082F00U_exact]
  exact q11EdgeS004G005082F00AtU_exact

end Li2Lean.P0.Q11Data
end
