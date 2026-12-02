/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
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
def q11EdgeS004G029082P08U : Rat := ((253861834046200850671 : Rat) / 389284149374231645000)
def q11EdgeS004G029082P08LogArgument : Rat := ((190278255076990874352191149830724041150241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082P08AtanArgument : Rat := ((253861834046200850671 : Rat) / 354728662912500000000)
theorem q11EdgeS004G029082P08U_exact : q11EdgeS004G029082X - pinnedEdge 8 = q11EdgeS004G029082P08U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (40 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (253861834046200850671 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 8) = N3.frac (253861834046200850671) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P08U = N3.frac (253861834046200850671) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253861834046200850671 : Int) * 389284149374231645000 = (253861834046200850671 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 8) = q11EdgeS004G029082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P08LogArgument_exact : q11EdgeS004G029082P08U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P08LogArgument := by
  have hBridge1 : q11EdgeS004G029082P08U = N3.frac (253861834046200850671) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (253861834046200850671 : Int) * (253861834046200850671 : Int) * (151542148954019096045439534119406025000000 : Int) = (64445830785300821369534899830724041150241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082P08U * q11EdgeS004G029082P08U) = N3.frac (64445830785300821369534899830724041150241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08U ^ 2) = (q11EdgeS004G029082P08U * q11EdgeS004G029082P08U) := pow_two q11EdgeS004G029082P08U
  have hBridge8 : (q11EdgeS004G029082P08U ^ 2) = N3.frac (64445830785300821369534899830724041150241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((64445830785300821369534899830724041150241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (190278255076990874352191149830724041150241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P08U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (190278255076990874352191149830724041150241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P08LogArgument = N3.frac (190278255076990874352191149830724041150241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (190278255076990874352191149830724041150241 : Int) * 151542148954019096045439534119406025000000 = (190278255076990874352191149830724041150241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082P08U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P08AtanArgument_exact : q11EdgeS004G029082P08U / q11EdgeS004G029082Y = q11EdgeS004G029082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P08U = N3.frac (253861834046200850671) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (253861834046200850671 : Int) * 77856829874846329 * (354728662912500000000 : Int) = (253861834046200850671 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P08U / q11EdgeS004G029082Y) = N3.frac (253861834046200850671) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P08AtanArgument = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (253861834046200850671 : Int) * 354728662912500000000 = (253861834046200850671 : Int) * 354728662912500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082P08U / q11EdgeS004G029082Y) = q11EdgeS004G029082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P08LogK : Int := 0
def q11EdgeS004G029082P08LogDown : Rat := ((86285051475 : Rat) / 68719476736)
def q11EdgeS004G029082P08LogUp : Rat := ((1380560823601 : Rat) / 1099511627776)
def q11EdgeS004G029082P08LogY : Rat := ((17565574739 : Rat) / 155004528211)
theorem q11EdgeS004G029082P08LogK_exact : logRed q11EdgeS004G029082P08LogArgument = q11EdgeS004G029082P08LogK := by
  have hBridge1 : q11EdgeS004G029082P08LogArgument = N3.frac (190278255076990874352191149830724041150241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (24459082027553945598691828407983168443361 : Int) * 190278255076990874352191149830724041150241 + (-30711135358124547668086617489692198949436 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P08LogArgument.num = (190278255076990874352191149830724041150241 : Int) ∧ q11EdgeS004G029082P08LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (24459082027553945598691828407983168443361) (-30711135358124547668086617489692198949436) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 190278255076990874352191149830724041150241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (190278255076990874352191149830724041150241 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 190278255076990874352191149830724041150241 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (303084297908038192090879068238812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190278255076990874352191149830724041150241 : Int) * 1 * (303084297908038192090879068238812050000000 : Int) = (190278255076990874352191149830724041150241 : Int) * 151542148954019096045439534119406025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P08LogArgument / pow2z (1 : Int)) = N3.frac (190278255076990874352191149830724041150241) (303084297908038192090879068238812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (303084297908038192090879068238812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303084297908038192090879068238812049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (190278255076990874352191149830724041150241 : Int) * 3 ≤ (4 : Int) * 303084297908038192090879068238812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641502426401180145306942823463076076549277 rfl
  have hBridge42 : (q11EdgeS004G029082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (303084297908038192090879068238812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303084297908038192090879068238812049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (190278255076990874352191149830724041150241 : Int) * 3 < (2 : Int) * 303084297908038192090879068238812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35333830585103761125184686985451976549276 rfl
  have hBridge46 : (q11EdgeS004G029082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 190278255076990874352191149830724041150241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G029082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G029082P08LogDown_exact : rdn (q11EdgeS004G029082P08LogArgument / pow2z q11EdgeS004G029082P08LogK) = q11EdgeS004G029082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogArgument = N3.frac (190278255076990874352191149830724041150241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190278255076990874352191149830724041150241 : Int) * 1 * (151542148954019096045439534119406025000000 : Int) = (190278255076990874352191149830724041150241 : Int) * 151542148954019096045439534119406025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P08LogArgument / pow2z q11EdgeS004G029082P08LogK) = N3.frac (190278255076990874352191149830724041150241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151542148954019096045439534119406025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1380560823600 : Int) * 151542148954019096045439534119406025000000 ≤ (190278255076990874352191149830724041150241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4690696255674414793014724956099284694016 rfl
  have hInt18 : (190278255076990874352191149830724041150241 : Int) * 1099511627776 < ((1380560823600 : Int)+1) * 151542148954019096045439534119406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146851452698344681252424809163306740305983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P08LogArgument / pow2z q11EdgeS004G029082P08LogK)) = N3.frac (1380560823600) 1099511627776 := root129_rdn_cert (1380560823600 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P08LogDown = N3.frac (86285051475) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1380560823600 : Int) * 68719476736 = (86285051475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P08LogArgument / pow2z q11EdgeS004G029082P08LogK)) = q11EdgeS004G029082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P08LogUp_exact : rup (q11EdgeS004G029082P08LogArgument / pow2z q11EdgeS004G029082P08LogK) = q11EdgeS004G029082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogArgument = N3.frac (190278255076990874352191149830724041150241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190278255076990874352191149830724041150241 : Int) * 1 * (151542148954019096045439534119406025000000 : Int) = (190278255076990874352191149830724041150241 : Int) * 151542148954019096045439534119406025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P08LogArgument / pow2z q11EdgeS004G029082P08LogK) = N3.frac (190278255076990874352191149830724041150241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151542148954019096045439534119406025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1380560823601 : Int)-1) * 151542148954019096045439534119406025000000 < (190278255076990874352191149830724041150241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4690696255674414793014724956099284694015 rfl
  have hInt18 : (190278255076990874352191149830724041150241 : Int) * 1099511627776 ≤ (1380560823601 : Int) * 151542148954019096045439534119406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146851452698344681252424809163306740305984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P08LogArgument / pow2z q11EdgeS004G029082P08LogK)) = N3.frac (1380560823601) 1099511627776 := root129_rup_cert (1380560823601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P08LogUp = N3.frac (1380560823601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1380560823601 : Int) * 1099511627776 = (1380560823601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P08LogArgument / pow2z q11EdgeS004G029082P08LogK)) = q11EdgeS004G029082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P08LogY_exact : logCoordinate q11EdgeS004G029082P08LogDown = q11EdgeS004G029082P08LogY := by
  have hBridge1 : q11EdgeS004G029082P08LogDown = N3.frac (86285051475) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((86285051475 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (17565574739 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P08LogDown - (1 : Rat)) = N3.frac (17565574739) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((86285051475 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (155004528211 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P08LogDown + (1 : Rat)) = N3.frac (155004528211) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17565574739 : Int) * 68719476736 * (155004528211 : Int) = (17565574739 : Int) * 68719476736 * (155004528211 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P08LogDown - (1 : Rat)) / (q11EdgeS004G029082P08LogDown + (1 : Rat))) = N3.frac (17565574739) (155004528211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P08LogDown = ((q11EdgeS004G029082P08LogDown - (1 : Rat)) / (q11EdgeS004G029082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P08LogDown = N3.frac (17565574739) (155004528211) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt23 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17565574739 : Int) * 155004528211 = (17565574739 : Int) * 155004528211 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P08LogDown = q11EdgeS004G029082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P08LogH0 : Rat := ((27862277063861304892735049407887339978202585292465600634213352589494143239453726630230092378015288090958164346568908 : Rat) / 27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465)
def q11EdgeS004G029082P08LogH1 : Rat := ((387883549486898524482483995978301599776044931712170795468989161911351269838000919931390364483 : Rat) / 1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665)
def q11EdgeS004G029082P08LogH2 : Rat := ((9700742593146661323696660426758773798501111516569632330560271977372768 : Rat) / 48058427067462969467750876679954629641628051838555431546854564460636865)
def q11EdgeS004G029082P08LogH3 : Rat := ((57726364116431629377676119678294735239228383199 : Rat) / 400046778000472563095842805321218517429563268613)
def q11EdgeS004G029082P08LogH4 : Rat := ((267067386168264197728820 : Rat) / 2378613972825554791191579)
def q11EdgeS004G029082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P08LogP1 : Rat := ((308549415911394918121 : Rat) / 24026403765914694860521)
def q11EdgeS004G029082P08LogP2 : Rat := ((95202742059262963471055595206784294170641 : Rat) / 577268077922759831307132475210993531644391441)
def q11EdgeS004G029082P08LogP3 : Rat := ((29374750455548778014157224855840626144465282574375131797085561 : Rat) / 13869675921345734334127237137072043186617042377649475193897421200761)
def q11EdgeS004G029082P08LogP4 : Rat := ((9063562095602557246492759435627513456417921919693449035738399888440193454026350881 : Rat) / 333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481)
def q11EdgeS004G029082P08LogP5 : Rat := ((2796556790674827544915643561424083135135465600703928329265379499961172321827165606355030853965411214601 : Rat) / 8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601)
def q11EdgeS004G029082P08LogP6 : Rat := ((862875964325763141467419031860105831773536939954105323593529064079885120061068249879806111215428722905812670512373554684721 : Rat) / 192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121)
theorem q11EdgeS004G029082P08LogH6_exact : hsum (q11EdgeS004G029082P08LogY ^ 2) 6 0 = q11EdgeS004G029082P08LogH6 := by
  have hBridge1 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt2 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge6 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge8 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P08LogH5_exact : hsum (q11EdgeS004G029082P08LogY ^ 2) 5 1 = q11EdgeS004G029082P08LogH5 := by
  have hBridge1 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt2 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge6 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge8 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (308549415911394918121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24026403765914694860521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH6)) = q11EdgeS004G029082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 5 0 q11EdgeS004G029082P08LogH6 q11EdgeS004G029082P08LogH5 q11EdgeS004G029082P08LogH6_exact hBridge32
theorem q11EdgeS004G029082P08LogH4_exact : hsum (q11EdgeS004G029082P08LogY ^ 2) 4 2 = q11EdgeS004G029082P08LogH4 := by
  have hBridge1 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt2 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge6 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge8 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogH4 = N3.frac (267067386168264197728820) (2378613972825554791191579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (264290441425061643465731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (308549415911394918121 : Int) * (1 : Int) * (264290441425061643465731 : Int) = (308549415911394918121 : Int) * 24026403765914694860521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH5) = N3.frac (308549415911394918121) (264290441425061643465731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (264290441425061643465731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2378613972825554791191579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 264290441425061643465731 + (308549415911394918121 : Int) * 9) * (2378613972825554791191579 : Int) = (267067386168264197728820 : Int) * 9 * 264290441425061643465731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH5)) = N3.frac (267067386168264197728820) (2378613972825554791191579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2378613972825554791191579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2378613972825554791191579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (267067386168264197728820 : Int) * 2378613972825554791191579 = (267067386168264197728820 : Int) * 2378613972825554791191579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH5)) = q11EdgeS004G029082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 4 1 q11EdgeS004G029082P08LogH5 q11EdgeS004G029082P08LogH4 q11EdgeS004G029082P08LogH5_exact hBridge32
theorem q11EdgeS004G029082P08LogH3_exact : hsum (q11EdgeS004G029082P08LogY ^ 2) 3 3 = q11EdgeS004G029082P08LogH3 := by
  have hBridge1 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt2 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge6 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge8 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogH3 = N3.frac (57726364116431629377676119678294735239228383199) (400046778000472563095842805321218517429563268613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P08LogH4 = N3.frac (267067386168264197728820) (2378613972825554791191579) := rfl
  have hInt19 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2378613972825554791191579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57149539714353223299406115045888359632794752659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (308549415911394918121 : Int) * (267067386168264197728820 : Int) * (57149539714353223299406115045888359632794752659 : Int) = (82403486011200868324286376058053658061947220 : Int) * 24026403765914694860521 * 2378613972825554791191579 := rfl
  have hBridge23 : ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH4) = N3.frac (82403486011200868324286376058053658061947220) (57149539714353223299406115045888359632794752659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57149539714353223299406115045888359632794752659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (400046778000472563095842805321218517429563268613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57149539714353223299406115045888359632794752659 + (82403486011200868324286376058053658061947220 : Int) * 7) * (400046778000472563095842805321218517429563268613 : Int) = (57726364116431629377676119678294735239228383199 : Int) * 7 * 57149539714353223299406115045888359632794752659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH4)) = N3.frac (57726364116431629377676119678294735239228383199) (400046778000472563095842805321218517429563268613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400046778000472563095842805321218517429563268613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (400046778000472563095842805321218517429563268613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57726364116431629377676119678294735239228383199 : Int) * 400046778000472563095842805321218517429563268613 = (57726364116431629377676119678294735239228383199 : Int) * 400046778000472563095842805321218517429563268613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH4)) = q11EdgeS004G029082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 3 2 q11EdgeS004G029082P08LogH4 q11EdgeS004G029082P08LogH3 q11EdgeS004G029082P08LogH4_exact hBridge32
theorem q11EdgeS004G029082P08LogH2_exact : hsum (q11EdgeS004G029082P08LogY ^ 2) 2 4 = q11EdgeS004G029082P08LogH2 := by
  have hBridge1 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt2 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge6 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge8 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogH2 = N3.frac (9700742593146661323696660426758773798501111516569632330560271977372768) (48058427067462969467750876679954629641628051838555431546854564460636865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P08LogH3 = N3.frac (57726364116431629377676119678294735239228383199) (400046778000472563095842805321218517429563268613) := rfl
  have hInt19 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (400046778000472563095842805321218517429563268613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9611685413492593893550175335990925928325610367711086309370912892127373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (308549415911394918121 : Int) * (57726364116431629377676119678294735239228383199 : Int) * (9611685413492593893550175335990925928325610367711086309370912892127373 : Int) = (17811435930813486029297018153569574035100229771709204237871817049079 : Int) * 24026403765914694860521 * 400046778000472563095842805321218517429563268613 := rfl
  have hBridge23 : ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH3) = N3.frac (17811435930813486029297018153569574035100229771709204237871817049079) (9611685413492593893550175335990925928325610367711086309370912892127373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9611685413492593893550175335990925928325610367711086309370912892127373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48058427067462969467750876679954629641628051838555431546854564460636865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9611685413492593893550175335990925928325610367711086309370912892127373 + (17811435930813486029297018153569574035100229771709204237871817049079 : Int) * 5) * (48058427067462969467750876679954629641628051838555431546854564460636865 : Int) = (9700742593146661323696660426758773798501111516569632330560271977372768 : Int) * 5 * 9611685413492593893550175335990925928325610367711086309370912892127373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH3)) = N3.frac (9700742593146661323696660426758773798501111516569632330560271977372768) (48058427067462969467750876679954629641628051838555431546854564460636865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48058427067462969467750876679954629641628051838555431546854564460636865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48058427067462969467750876679954629641628051838555431546854564460636865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9700742593146661323696660426758773798501111516569632330560271977372768 : Int) * 48058427067462969467750876679954629641628051838555431546854564460636865 = (9700742593146661323696660426758773798501111516569632330560271977372768 : Int) * 48058427067462969467750876679954629641628051838555431546854564460636865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH3)) = q11EdgeS004G029082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 2 3 q11EdgeS004G029082P08LogH3 q11EdgeS004G029082P08LogH2 q11EdgeS004G029082P08LogH3_exact hBridge32
theorem q11EdgeS004G029082P08LogH1_exact : hsum (q11EdgeS004G029082P08LogY ^ 2) 1 5 = q11EdgeS004G029082P08LogH1 := by
  have hBridge1 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt2 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge6 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge8 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogH1 = N3.frac (387883549486898524482483995978301599776044931712170795468989161911351269838000919931390364483) (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P08LogH2 = N3.frac (9700742593146661323696660426758773798501111516569632330560271977372768) (48058427067462969467750876679954629641628051838555431546854564460636865) := rfl
  have hInt19 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48058427067462969467750876679954629641628051838555431546854564460636865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (308549415911394918121 : Int) * (9700742593146661323696660426758773798501111516569632330560271977372768 : Int) * (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 : Int) = (2993158461022192862023528824985105308331799398790603545530928733565314288203864656055128928 : Int) * 24026403765914694860521 * 48058427067462969467750876679954629641628051838555431546854564460636865 := rfl
  have hBridge23 : ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH2) = N3.frac (2993158461022192862023528824985105308331799398790603545530928733565314288203864656055128928) (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 + (2993158461022192862023528824985105308331799398790603545530928733565314288203864656055128928 : Int) * 3) * (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 : Int) = (387883549486898524482483995978301599776044931712170795468989161911351269838000919931390364483 : Int) * 3 * 1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH2)) = N3.frac (387883549486898524482483995978301599776044931712170795468989161911351269838000919931390364483) (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387883549486898524482483995978301599776044931712170795468989161911351269838000919931390364483 : Int) * 1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 = (387883549486898524482483995978301599776044931712170795468989161911351269838000919931390364483 : Int) * 1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH2)) = q11EdgeS004G029082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 1 4 q11EdgeS004G029082P08LogH2 q11EdgeS004G029082P08LogH1 q11EdgeS004G029082P08LogH2_exact hBridge32
theorem q11EdgeS004G029082P08LogH0_exact : hsum (q11EdgeS004G029082P08LogY ^ 2) 0 6 = q11EdgeS004G029082P08LogH0 := by
  have hBridge1 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt2 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge6 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge8 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P08LogH0 = N3.frac (27862277063861304892735049407887339978202585292465600634213352589494143239453726630230092378015288090958164346568908) (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P08LogH1 = N3.frac (387883549486898524482483995978301599776044931712170795468989161911351269838000919931390364483) (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665) := rfl
  have hInt19 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (308549415911394918121 : Int) * (387883549486898524482483995978301599776044931712170795468989161911351269838000919931390364483 : Int) * (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 : Int) = (119681242635821185718528346988916526717799874514037029797072195024714531182854731048766562453058625620672131496443 : Int) * 24026403765914694860521 * 1154671173077628994861381401459949483403139396940140575770374699533357866649391165826005706665 := rfl
  have hBridge23 : ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH1) = N3.frac (119681242635821185718528346988916526717799874514037029797072195024714531182854731048766562453058625620672131496443) (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 + (119681242635821185718528346988916526717799874514037029797072195024714531182854731048766562453058625620672131496443 : Int) * 1) * (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 : Int) = (27862277063861304892735049407887339978202585292465600634213352589494143239453726630230092378015288090958164346568908 : Int) * 1 * 27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH1)) = N3.frac (27862277063861304892735049407887339978202585292465600634213352589494143239453726630230092378015288090958164346568908) (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27862277063861304892735049407887339978202585292465600634213352589494143239453726630230092378015288090958164346568908 : Int) * 27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 = (27862277063861304892735049407887339978202585292465600634213352589494143239453726630230092378015288090958164346568908 : Int) * 27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P08LogY ^ 2) * q11EdgeS004G029082P08LogH1)) = q11EdgeS004G029082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 0 5 q11EdgeS004G029082P08LogH1 q11EdgeS004G029082P08LogH0 q11EdgeS004G029082P08LogH1_exact hBridge32
theorem q11EdgeS004G029082P08LogP0_exact : (q11EdgeS004G029082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P08LogP0 := by
  have hBridge1 : q11EdgeS004G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P08LogP1_exact : (q11EdgeS004G029082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P08LogP1 := by
  have hBridge1 : q11EdgeS004G029082P08LogP1 = N3.frac (308549415911394918121) (24026403765914694860521) := rfl
  have hBridge2 : q11EdgeS004G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt4 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge8 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge10 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (308549415911394918121 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 1 * 24026403765914694860521 := rfl
  have hBridge15 : (q11EdgeS004G029082P08LogP0 * (q11EdgeS004G029082P08LogY ^ 2)) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308549415911394918121 : Int) * 24026403765914694860521 = (308549415911394918121 : Int) * 24026403765914694860521 := rfl
  have hBridge19 : (q11EdgeS004G029082P08LogP0 * (q11EdgeS004G029082P08LogY ^ 2)) = q11EdgeS004G029082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 0 q11EdgeS004G029082P08LogP0 q11EdgeS004G029082P08LogP1 q11EdgeS004G029082P08LogP0_exact hBridge19
theorem q11EdgeS004G029082P08LogP2_exact : (q11EdgeS004G029082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P08LogP2 := by
  have hBridge1 : q11EdgeS004G029082P08LogP2 = N3.frac (95202742059262963471055595206784294170641) (577268077922759831307132475210993531644391441) := rfl
  have hBridge2 : q11EdgeS004G029082P08LogP1 = N3.frac (308549415911394918121) (24026403765914694860521) := rfl
  have hBridge3 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt4 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge8 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge10 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge9.trans hBridge8
  have hInt11 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577268077922759831307132475210993531644391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (308549415911394918121 : Int) * (308549415911394918121 : Int) * (577268077922759831307132475210993531644391441 : Int) = (95202742059262963471055595206784294170641 : Int) * 24026403765914694860521 * 24026403765914694860521 := rfl
  have hBridge15 : (q11EdgeS004G029082P08LogP1 * (q11EdgeS004G029082P08LogY ^ 2)) = N3.frac (95202742059262963471055595206784294170641) (577268077922759831307132475210993531644391441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577268077922759831307132475210993531644391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577268077922759831307132475210993531644391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95202742059262963471055595206784294170641 : Int) * 577268077922759831307132475210993531644391441 = (95202742059262963471055595206784294170641 : Int) * 577268077922759831307132475210993531644391441 := rfl
  have hBridge19 : (q11EdgeS004G029082P08LogP1 * (q11EdgeS004G029082P08LogY ^ 2)) = q11EdgeS004G029082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 1 q11EdgeS004G029082P08LogP1 q11EdgeS004G029082P08LogP2 q11EdgeS004G029082P08LogP1_exact hBridge19
theorem q11EdgeS004G029082P08LogP3_exact : (q11EdgeS004G029082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P08LogP3 := by
  have hBridge1 : q11EdgeS004G029082P08LogP3 = N3.frac (29374750455548778014157224855840626144465282574375131797085561) (13869675921345734334127237137072043186617042377649475193897421200761) := rfl
  have hBridge2 : q11EdgeS004G029082P08LogP2 = N3.frac (95202742059262963471055595206784294170641) (577268077922759831307132475210993531644391441) := rfl
  have hBridge3 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt4 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge8 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge10 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge9.trans hBridge8
  have hInt11 : (577268077922759831307132475210993531644391441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13869675921345734334127237137072043186617042377649475193897421200761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95202742059262963471055595206784294170641 : Int) * (308549415911394918121 : Int) * (13869675921345734334127237137072043186617042377649475193897421200761 : Int) = (29374750455548778014157224855840626144465282574375131797085561 : Int) * 577268077922759831307132475210993531644391441 * 24026403765914694860521 := rfl
  have hBridge15 : (q11EdgeS004G029082P08LogP2 * (q11EdgeS004G029082P08LogY ^ 2)) = N3.frac (29374750455548778014157224855840626144465282574375131797085561) (13869675921345734334127237137072043186617042377649475193897421200761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13869675921345734334127237137072043186617042377649475193897421200761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13869675921345734334127237137072043186617042377649475193897421200761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29374750455548778014157224855840626144465282574375131797085561 : Int) * 13869675921345734334127237137072043186617042377649475193897421200761 = (29374750455548778014157224855840626144465282574375131797085561 : Int) * 13869675921345734334127237137072043186617042377649475193897421200761 := rfl
  have hBridge19 : (q11EdgeS004G029082P08LogP2 * (q11EdgeS004G029082P08LogY ^ 2)) = q11EdgeS004G029082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 2 q11EdgeS004G029082P08LogP2 q11EdgeS004G029082P08LogP3 q11EdgeS004G029082P08LogP2_exact hBridge19
theorem q11EdgeS004G029082P08LogP4_exact : (q11EdgeS004G029082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P08LogP4 := by
  have hBridge1 : q11EdgeS004G029082P08LogP4 = N3.frac (9063562095602557246492759435627513456417921919693449035738399888440193454026350881) (333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481) := rfl
  have hBridge2 : q11EdgeS004G029082P08LogP3 = N3.frac (29374750455548778014157224855840626144465282574375131797085561) (13869675921345734334127237137072043186617042377649475193897421200761) := rfl
  have hBridge3 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt4 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge8 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge10 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge9.trans hBridge8
  have hInt11 : (13869675921345734334127237137072043186617042377649475193897421200761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29374750455548778014157224855840626144465282574375131797085561 : Int) * (308549415911394918121 : Int) * (333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481 : Int) = (9063562095602557246492759435627513456417921919693449035738399888440193454026350881 : Int) * 13869675921345734334127237137072043186617042377649475193897421200761 * 24026403765914694860521 := rfl
  have hBridge15 : (q11EdgeS004G029082P08LogP3 * (q11EdgeS004G029082P08LogY ^ 2)) = N3.frac (9063562095602557246492759435627513456417921919693449035738399888440193454026350881) (333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9063562095602557246492759435627513456417921919693449035738399888440193454026350881 : Int) * 333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481 = (9063562095602557246492759435627513456417921919693449035738399888440193454026350881 : Int) * 333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481 := rfl
  have hBridge19 : (q11EdgeS004G029082P08LogP3 * (q11EdgeS004G029082P08LogY ^ 2)) = q11EdgeS004G029082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 3 q11EdgeS004G029082P08LogP3 q11EdgeS004G029082P08LogP4 q11EdgeS004G029082P08LogP3_exact hBridge19
theorem q11EdgeS004G029082P08LogP5_exact : (q11EdgeS004G029082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P08LogP5 := by
  have hBridge1 : q11EdgeS004G029082P08LogP5 = N3.frac (2796556790674827544915643561424083135135465600703928329265379499961172321827165606355030853965411214601) (8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601) := rfl
  have hBridge2 : q11EdgeS004G029082P08LogP4 = N3.frac (9063562095602557246492759435627513456417921919693449035738399888440193454026350881) (333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481) := rfl
  have hBridge3 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt4 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge8 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge10 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge9.trans hBridge8
  have hInt11 : (333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9063562095602557246492759435627513456417921919693449035738399888440193454026350881 : Int) * (308549415911394918121 : Int) * (8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601 : Int) = (2796556790674827544915643561424083135135465600703928329265379499961172321827165606355030853965411214601 : Int) * 333238433788637516554511226972568393478539508496433066600396738682065762380776671234056481 * 24026403765914694860521 := rfl
  have hBridge15 : (q11EdgeS004G029082P08LogP4 * (q11EdgeS004G029082P08LogY ^ 2)) = N3.frac (2796556790674827544915643561424083135135465600703928329265379499961172321827165606355030853965411214601) (8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2796556790674827544915643561424083135135465600703928329265379499961172321827165606355030853965411214601 : Int) * 8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601 = (2796556790674827544915643561424083135135465600703928329265379499961172321827165606355030853965411214601 : Int) * 8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601 := rfl
  have hBridge19 : (q11EdgeS004G029082P08LogP4 * (q11EdgeS004G029082P08LogY ^ 2)) = q11EdgeS004G029082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 4 q11EdgeS004G029082P08LogP4 q11EdgeS004G029082P08LogP5 q11EdgeS004G029082P08LogP4_exact hBridge19
theorem q11EdgeS004G029082P08LogP6_exact : (q11EdgeS004G029082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P08LogP6 := by
  have hBridge1 : q11EdgeS004G029082P08LogP6 = N3.frac (862875964325763141467419031860105831773536939954105323593529064079885120061068249879806111215428722905812670512373554684721) (192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121) := rfl
  have hBridge2 : q11EdgeS004G029082P08LogP5 = N3.frac (2796556790674827544915643561424083135135465600703928329265379499961172321827165606355030853965411214601) (8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601) := rfl
  have hBridge3 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hInt4 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge8 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge10 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge9.trans hBridge8
  have hInt11 : (8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2796556790674827544915643561424083135135465600703928329265379499961172321827165606355030853965411214601 : Int) * (308549415911394918121 : Int) * (192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121 : Int) = (862875964325763141467419031860105831773536939954105323593529064079885120061068249879806111215428722905812670512373554684721 : Int) * 8006521160526835124680092658267943276041785113405934662169200691044568169775143405247135877507136930833331086601 * 24026403765914694860521 := rfl
  have hBridge15 : (q11EdgeS004G029082P08LogP5 * (q11EdgeS004G029082P08LogY ^ 2)) = N3.frac (862875964325763141467419031860105831773536939954105323593529064079885120061068249879806111215428722905812670512373554684721) (192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (862875964325763141467419031860105831773536939954105323593529064079885120061068249879806111215428722905812670512373554684721 : Int) * 192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121 = (862875964325763141467419031860105831773536939954105323593529064079885120061068249879806111215428722905812670512373554684721 : Int) * 192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121 := rfl
  have hBridge19 : (q11EdgeS004G029082P08LogP5 * (q11EdgeS004G029082P08LogY ^ 2)) = q11EdgeS004G029082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08LogY ^ 2) 5 q11EdgeS004G029082P08LogP5 q11EdgeS004G029082P08LogP6 q11EdgeS004G029082P08LogP5_exact hBridge19
def q11EdgeS004G029082P08LogPositive : QI := ⟨((250274909367 : Rat) / 1099511627776), ((250274909371 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P08LogPositive_exact : logPos q11EdgeS004G029082P08LogArgument q11EdgeS004G029082P08LogK = q11EdgeS004G029082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P08LogArgument q11EdgeS004G029082P08LogK q11EdgeS004G029082P08LogDown q11EdgeS004G029082P08LogUp q11EdgeS004G029082P08LogY q11EdgeS004G029082P08LogH0 q11EdgeS004G029082P08LogP6 q11EdgeS004G029082P08LogPositive
    q11EdgeS004G029082P08LogDown_exact q11EdgeS004G029082P08LogUp_exact q11EdgeS004G029082P08LogY_exact q11EdgeS004G029082P08LogH0_exact q11EdgeS004G029082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P08LogDown = N3.frac (86285051475) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G029082P08LogUp = N3.frac (1380560823601) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P08LogY = N3.frac (17565574739) (155004528211) := rfl
  have hBridge7 : q11EdgeS004G029082P08LogH0 = N3.frac (27862277063861304892735049407887339978202585292465600634213352589494143239453726630230092378015288090958164346568908) (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465) := rfl
  have hBridge8 : q11EdgeS004G029082P08LogP6 = N3.frac (862875964325763141467419031860105831773536939954105323593529064079885120061068249879806111215428722905812670512373554684721) (192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (86285051475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86285051474 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (155004528211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155004528210 rfl
  have hInt15 : (0 : Int) * 155004528211 ≤ (17565574739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17565574739 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G029082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17565574739 : Int) * (27862277063861304892735049407887339978202585292465600634213352589494143239453726630230092378015288090958164346568908 : Int) * (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 : Int) = (489416910163981227023403888499102766479020142837826681526800445382518559275396008655381304432901783446342265951901251687615012 : Int) * 155004528211 * 27742595821225483707016521060898423451484785417951563604416280394469428708270871899181325815562229465337492215072465 := rfl
  have hBridge21 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0) = N3.frac (489416910163981227023403888499102766479020142837826681526800445382518559275396008655381304432901783446342265951901251687615012) (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (489416910163981227023403888499102766479020142837826681526800445382518559275396008655381304432901783446342265951901251687615012 : Int) * (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 : Int) = (978833820327962454046807776998205532958040285675653363053600890765037118550792017310762608865803566892684531903802503375230024 : Int) * 1 * 4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) = N3.frac (978833820327962454046807776998205532958040285675653363053600890765037118550792017310762608865803566892684531903802503375230024) (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29817897157776282732037773664500001603236572085824346531098556359837128039673377996825052120478900017322490126028549497441578723169184515592482531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17565574739 : Int) * (862875964325763141467419031860105831773536939954105323593529064079885120061068249879806111215428722905812670512373554684721 : Int) * (29817897157776282732037773664500001603236572085824346531098556359837128039673377996825052120478900017322490126028549497441578723169184515592482531 : Int) = (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819 : Int) * 155004528211 * 192367910163157644579334551170404591705096532638381880975760782123420310738481732811091857247799355500355616162732449255321315066979121 := rfl
  have hBridge31 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) = N3.frac (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819) (29817897157776282732037773664500001603236572085824346531098556359837128039673377996825052120478900017322490126028549497441578723169184515592482531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (155004528211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17565574739 : Int) * (17565574739 : Int) * (24026403765914694860521 : Int) = (308549415911394918121 : Int) * 155004528211 * 155004528211 := rfl
  have hBridge36 : (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) = N3.frac (308549415911394918121) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G029082P08LogY ^ 2) = (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogY) := pow_two q11EdgeS004G029082P08LogY
  have hBridge38 : (q11EdgeS004G029082P08LogY ^ 2) = N3.frac (308549415911394918121) (24026403765914694860521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 24026403765914694860521 - (308549415911394918121 : Int) * 1) * (24026403765914694860521 : Int) = (23717854350003299942400 : Int) * 1 * 24026403765914694860521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2)) = N3.frac (23717854350003299942400) (24026403765914694860521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29817897157776282732037773664500001603236572085824346531098556359837128039673377996825052120478900017322490126028549497441578723169184515592482531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (24026403765914694860521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29434972819977964051666415090208822989015058004384928484676632032420504267227022653690594418811496543004904135304148364105564287076508532893286400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23717854350003299942400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819 : Int) * 24026403765914694860521 * (29434972819977964051666415090208822989015058004384928484676632032420504267227022653690594418811496543004904135304148364105564287076508532893286400 : Int) = (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819 : Int) * 29817897157776282732037773664500001603236572085824346531098556359837128039673377996825052120478900017322490126028549497441578723169184515592482531 * (23717854350003299942400 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))) = N3.frac (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819) (29434972819977964051666415090208822989015058004384928484676632032420504267227022653690594418811496543004904135304148364105564287076508532893286400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (29434972819977964051666415090208822989015058004384928484676632032420504267227022653690594418811496543004904135304148364105564287076508532893286400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819 : Int) * (14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200 : Int) = (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819 : Int) * 1 * 29434972819977964051666415090208822989015058004384928484676632032420504267227022653690594418811496543004904135304148364105564287076508532893286400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2)))) = N3.frac (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819) (14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G029082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G029082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G029082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G029082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1380560823601 : Int) * 68719476736 - (86285051475 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS004G029082P08LogUp - q11EdgeS004G029082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1380560823600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86285051475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1380560823600 : Int) = (1 : Int) * 1099511627776 * (86285051475 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G029082P08LogUp - q11EdgeS004G029082P08LogDown) / q11EdgeS004G029082P08LogDown) = N3.frac (1) (1380560823600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((978833820327962454046807776998205532958040285675653363053600890765037118550792017310762608865803566892684531903802503375230024 : Int) * 14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200 - (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819 : Int) * 4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115) * (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) = (110551609444242263860671345206572192939083486579852469618797513851409697197136496846226984377646040176322650585301046820315780682973069440187577533 : Int) * 4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 * 14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) = N3.frac (110551609444242263860671345206572192939083486579852469618797513851409697197136496846226984377646040176322650585301046820315780682973069440187577533) (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G029082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((110551609444242263860671345206572192939083486579852469618797513851409697197136496846226984377646040176322650585301046820315780682973069440187577533 : Int) * 1 + (0 : Int) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600) * (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) = (110551609444242263860671345206572192939083486579852469618797513851409697197136496846226984377646040176322650585301046820315780682973069440187577533 : Int) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) + ((q11EdgeS004G029082P08LogK : Rat) * L2.lo)) = N3.frac (110551609444242263860671345206572192939083486579852469618797513851409697197136496846226984377646040176322650585301046820315780682973069440187577533) (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((978833820327962454046807776998205532958040285675653363053600890765037118550792017310762608865803566892684531903802503375230024 : Int) * 14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200 + (15156912241850890204657379137569711180467824041141192291459914831863942342966682587443662013383559362129373721418279099101570306862819 : Int) * 4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115) * (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) = (110551609445242620068633503960079579962163087517763346005512832542646051576039517040862785428417321869205965503201585485929387103513773080440523587 : Int) * 4300227976617516201856363197427105326891097411154154566552304178592222770588225652326218965182698179985960758687192780501810115 * 14717486409988982025833207545104411494507529002192464242338316016210252133613511326845297209405748271502452067652074182052782143538254266446643200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) = N3.frac (110551609445242620068633503960079579962163087517763346005512832542646051576039517040862785428417321869205965503201585485929387103513773080440523587) (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1380560823600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((110551609445242620068633503960079579962163087517763346005512832542646051576039517040862785428417321869205965503201585485929387103513773080440523587 : Int) * 1380560823600 + (1 : Int) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600) * (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) = (110551609445594416992917627479845736427352561969628958438550115580319788755477569233617508092406071903087768386022126880171307882300488907349609283 : Int) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 * 1380560823600 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) + ((q11EdgeS004G029082P08LogUp - q11EdgeS004G029082P08LogDown) / q11EdgeS004G029082P08LogDown)) = N3.frac (110551609445594416992917627479845736427352561969628958438550115580319788755477569233617508092406071903087768386022126880171307882300488907349609283) (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G029082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((110551609445594416992917627479845736427352561969628958438550115580319788755477569233617508092406071903087768386022126880171307882300488907349609283 : Int) * 1 + (0 : Int) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600) * (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Int) = (110551609445594416992917627479845736427352561969628958438550115580319788755477569233617508092406071903087768386022126880171307882300488907349609283 : Int) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) + ((q11EdgeS004G029082P08LogUp - q11EdgeS004G029082P08LogDown) / q11EdgeS004G029082P08LogDown)) + ((q11EdgeS004G029082P08LogK : Rat) * L2.hi)) = N3.frac (110551609445594416992917627479845736427352561969628958438550115580319788755477569233617508092406071903087768386022126880171307882300488907349609283) (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (250274909367 : Int) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 ≤ (110551609444242263860671345206572192939083486579852469618797513851409697197136496846226984377646040176322650585301046820315780682973069440187577533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83885808870112492910870837498038241321223102624498613927346424135597002869777744272664878319139293877040721109109608596261736684679475377270161408 rfl
  have hInt114 : (110551609444242263860671345206572192939083486579852469618797513851409697197136496846226984377646040176322650585301046820315780682973069440187577533 : Int) * 1099511627776 < ((250274909367 : Int)+1) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401791242659523913941625011490407337997525354447852706069818004399341317539468129513229929591250399082540197123408839411480074052082915415469064191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) + ((q11EdgeS004G029082P08LogK : Rat) * L2.lo))) = N3.frac (250274909367) 1099511627776 := root129_rdn_cert (250274909367 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((250274909371 : Int)-1) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 < (110551609445594416992917627479845736427352561969628958438550115580319788755477569233617508092406071903087768386022126880171307882300488907349609283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113562745719730089964750751434957745860586622427492842500819786195571012499241309527913255708888954885525889580120486896169695203268411584946372607 rfl
  have hInt118 : (110551609445594416992917627479845736427352561969628958438550115580319788755477569233617508092406071903087768386022126880171307882300488907349609283 : Int) * 1099511627776 ≤ (250274909371 : Int) * 485677051529636406852495848988445579318748457072351319997164428534938320409245873785894807910389692959580918232518448007741810736762390792739225600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372114305809906316887745097553487833458161834644858477496344642339367307910004564257981552201500738074055028652397961111572115533493979207792852992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) + ((q11EdgeS004G029082P08LogUp - q11EdgeS004G029082P08LogDown) / q11EdgeS004G029082P08LogDown)) + ((q11EdgeS004G029082P08LogK : Rat) * L2.hi))) = N3.frac (250274909371) 1099511627776 := root129_rup_cert (250274909371 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G029082P08LogPositive.lo = N3.frac (250274909367) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G029082P08LogPositive.hi = N3.frac (250274909371) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (250274909367 : Int) * 1099511627776 = (250274909367 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) + ((q11EdgeS004G029082P08LogK : Rat) * L2.lo))) = q11EdgeS004G029082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (250274909371 : Int) * 1099511627776 = (250274909371 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P08LogY * q11EdgeS004G029082P08LogP6) / ((1 : Rat) - (q11EdgeS004G029082P08LogY ^ 2))))) + ((q11EdgeS004G029082P08LogUp - q11EdgeS004G029082P08LogDown) / q11EdgeS004G029082P08LogDown)) + ((q11EdgeS004G029082P08LogK : Rat) * L2.hi))) = q11EdgeS004G029082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G029082P08LogValue : QI := ⟨((250274909367 : Rat) / 1099511627776), ((250274909371 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P08LogValue_exact : logI q11EdgeS004G029082P08LogArgument = q11EdgeS004G029082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P08LogArgument q11EdgeS004G029082P08LogK q11EdgeS004G029082P08LogPositive q11EdgeS004G029082P08LogValue q11EdgeS004G029082P08LogK_exact q11EdgeS004G029082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P08LogArgument = N3.frac (190278255076990874352191149830724041150241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (190278255076990874352191149830724041150241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190278255076990874352191149830724041150240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P08LogPositive.lo = N3.frac (250274909367) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G029082P08LogPositive.hi = N3.frac (250274909371) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082P08LogValue.lo = N3.frac (250274909367) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G029082P08LogValue.hi = N3.frac (250274909371) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (250274909367 : Int) * 1099511627776 = (250274909367 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G029082P08LogPositive.lo = q11EdgeS004G029082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (250274909371 : Int) * 1099511627776 = (250274909371 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082P08LogPositive.hi = q11EdgeS004G029082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P08AtanMagnitude : Rat := ((253861834046200850671 : Rat) / 354728662912500000000)
def q11EdgeS004G029082P08AtanReduced : Rat := ((253861834046200850671 : Rat) / 354728662912500000000)
def q11EdgeS004G029082P08AtanRatio : Rat := ((-48738652552696597316 : Rat) / 2180500153788602552013)
def q11EdgeS004G029082P08AtanDown : Rat := ((-24576340943 : Rat) / 1099511627776)
def q11EdgeS004G029082P08AtanUp : Rat := ((-12288170471 : Rat) / 549755813888)
def q11EdgeS004G029082P08AtanIndex : Nat := 3
theorem q11EdgeS004G029082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P08AtanArgument = q11EdgeS004G029082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P08AtanArgument = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (0 : Int) * 354728662912500000000 ≤ (253861834046200850671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253861834046200850671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P08AtanMagnitude = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (253861834046200850671 : Int) * 354728662912500000000 = (253861834046200850671 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082P08AtanArgument = q11EdgeS004G029082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P08AtanMagnitude = q11EdgeS004G029082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P08AtanMagnitude = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (253861834046200850671 : Int) * 1 ≤ (1 : Int) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100866828866299149329 rfl
  have hBridge6 : q11EdgeS004G029082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P08AtanReduced = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (253861834046200850671 : Int) * 354728662912500000000 = (253861834046200850671 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082P08AtanMagnitude = q11EdgeS004G029082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P08AtanIndex_exact : atIdx q11EdgeS004G029082P08AtanReduced = q11EdgeS004G029082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P08AtanReduced = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt12 : (1 : Int) * 354728662912500000000 ≤ (253861834046200850671 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1676166009457106805368 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt24 : (3 : Int) * 354728662912500000000 ≤ (253861834046200850671 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 966708683632106805368 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt36 : (5 : Int) * 354728662912500000000 ≤ (253861834046200850671 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257251357807106805368 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G029082P08AtanIndex]
theorem q11EdgeS004G029082P08AtanRatio_exact : (q11EdgeS004G029082P08AtanReduced - (q11EdgeS004G029082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P08AtanReduced * ((q11EdgeS004G029082P08AtanIndex : Rat) / 4)) = q11EdgeS004G029082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P08AtanReduced = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G029082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G029082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((253861834046200850671 : Int) * 4 - (3 : Int) * 354728662912500000000) * (354728662912500000000 : Int) = (-12184663138174149329 : Int) * 354728662912500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082P08AtanReduced - ((q11EdgeS004G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12184663138174149329) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472971550550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253861834046200850671 : Int) * (3 : Int) * (472971550550000000000 : Int) = (253861834046200850671 : Int) * 354728662912500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082P08AtanReduced * ((q11EdgeS004G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (253861834046200850671) (472971550550000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (472971550550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472971550550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 472971550550000000000 + (253861834046200850671 : Int) * 1) * (472971550550000000000 : Int) = (726833384596200850671 : Int) * 1 * 472971550550000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P08AtanReduced * ((q11EdgeS004G029082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (726833384596200850671) (472971550550000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (472971550550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2180500153788602552013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (726833384596200850671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-12184663138174149329 : Int) * 472971550550000000000 * (2180500153788602552013 : Int) = (-48738652552696597316 : Int) * 354728662912500000000 * (726833384596200850671 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P08AtanReduced - ((q11EdgeS004G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P08AtanReduced * ((q11EdgeS004G029082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-48738652552696597316) (2180500153788602552013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P08AtanRatio = N3.frac (-48738652552696597316) (2180500153788602552013) := rfl
  have hInt35 : (2180500153788602552013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2180500153788602552013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-48738652552696597316 : Int) * 2180500153788602552013 = (-48738652552696597316 : Int) * 2180500153788602552013 := rfl
  have hBridge38 : ((q11EdgeS004G029082P08AtanReduced - ((q11EdgeS004G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P08AtanReduced * ((q11EdgeS004G029082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P08AtanDown_exact : rdn q11EdgeS004G029082P08AtanRatio = q11EdgeS004G029082P08AtanDown := by
  have hBridge1 : q11EdgeS004G029082P08AtanRatio = N3.frac (-48738652552696597316) (2180500153788602552013) := rfl
  have hInt2 : 0 < (2180500153788602552013 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-24576340943 : Int) * 2180500153788602552013 ≤ (-48738652552696597316 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1948296132619826319043 rfl
  have hInt4 : (-48738652552696597316 : Int) * 1099511627776 < ((-24576340943 : Int)+1) * 2180500153788602552013 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232204021168776232969 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P08AtanRatio) = N3.frac (-24576340943) 1099511627776 := root129_rdn_cert (-24576340943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24576340943 : Int) * 1099511627776 = (-24576340943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P08AtanRatio) = q11EdgeS004G029082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P08AtanUp_exact : rup q11EdgeS004G029082P08AtanRatio = q11EdgeS004G029082P08AtanUp := by
  have hBridge1 : q11EdgeS004G029082P08AtanRatio = N3.frac (-48738652552696597316) (2180500153788602552013) := rfl
  have hInt2 : 0 < (2180500153788602552013 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-24576340942 : Int)-1) * 2180500153788602552013 < (-48738652552696597316 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1948296132619826319042 rfl
  have hInt4 : (-48738652552696597316 : Int) * 1099511627776 ≤ (-24576340942 : Int) * 2180500153788602552013 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232204021168776232970 rfl
  have hBridge5 : (rup q11EdgeS004G029082P08AtanRatio) = N3.frac (-24576340942) 1099511627776 := root129_rup_cert (-24576340942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P08AtanUp = N3.frac (-12288170471) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24576340942 : Int) * 549755813888 = (-12288170471 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P08AtanRatio) = q11EdgeS004G029082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P08AtanH0 : Rat := ((116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329 : Rat) / (45 * 2 ^ 400))
def q11EdgeS004G029082P08AtanH1 : Rat := ((32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159 : Rat) / (45 * 2 ^ 320))
def q11EdgeS004G029082P08AtanH2 : Rat := ((15895951017747308549510489257890503665853488269078336123618174753813499769 : Rat) / (45 * 2 ^ 240))
def q11EdgeS004G029082P08AtanH3 : Rat := ((13148405516319262109663428853069565371214162198749 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G029082P08AtanH4 : Rat := ((1208431640632145610782245 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G029082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P08AtanP1 : Rat := ((603996534146578129249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G029082P08AtanP2 : Rat := ((364811813261078520074685193906136549304001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G029082P08AtanP3 : Rat := ((220345070825420096342703697757069244595697026630658719570825249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G029082P08AtanP4 : Rat := ((133087659094836025555767595630696252541745162536814438276370106698948235157514608001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G029082P08AtanP5 : Rat := ((80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G029082P08AtanP6 : Rat := ((48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G029082P08AtanH6_exact : hsum (-q11EdgeS004G029082P08AtanDown ^ 2) 6 0 = q11EdgeS004G029082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge8 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (-603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P08AtanH5_exact : hsum (-q11EdgeS004G029082P08AtanDown ^ 2) 5 1 = q11EdgeS004G029082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge8 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (-603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-603996534146578129249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH6)) = q11EdgeS004G029082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P08AtanDown ^ 2) 5 0 q11EdgeS004G029082P08AtanH6 q11EdgeS004G029082P08AtanH5 q11EdgeS004G029082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eac9b404b6997cfa : q11EdgeS004G029082P08AtanH4 = N3.frac (1208431640632145610782245) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanH4_exact : hsum (-q11EdgeS004G029082P08AtanDown ^ 2) 4 2 = q11EdgeS004G029082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge8 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (-603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P08AtanH4 = N3.frac (1208431640632145610782245) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eac9b404b6997cfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-603996534146578129249 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-54908775831507102659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH5) = N3.frac (-54908775831507102659) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-54908775831507102659 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208431640632145610782245 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH5)) = N3.frac (1208431640632145610782245) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208431640632145610782245 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208431640632145610782245 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH5)) = q11EdgeS004G029082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P08AtanDown ^ 2) 4 1 q11EdgeS004G029082P08AtanH5 q11EdgeS004G029082P08AtanH4 q11EdgeS004G029082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f0e61938b4dd784c : q11EdgeS004G029082P08AtanH3 = N3.frac (13148405516319262109663428853069565371214162198749) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanH3_exact : hsum (-q11EdgeS004G029082P08AtanDown ^ 2) 3 3 = q11EdgeS004G029082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge8 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (-603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P08AtanH3 = N3.frac (13148405516319262109663428853069565371214162198749) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0e61938b4dd784c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P08AtanH4 = N3.frac (1208431640632145610782245) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eac9b404b6997cfa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-603996534146578129249 : Int) * (1208431640632145610782245 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-729888522694879167104948768140257955604384005 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH4) = N3.frac (-729888522694879167104948768140257955604384005) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-729888522694879167104948768140257955604384005 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13148405516319262109663428853069565371214162198749 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH4)) = N3.frac (13148405516319262109663428853069565371214162198749) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13148405516319262109663428853069565371214162198749 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13148405516319262109663428853069565371214162198749 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH4)) = q11EdgeS004G029082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P08AtanDown ^ 2) 3 2 q11EdgeS004G029082P08AtanH4 q11EdgeS004G029082P08AtanH3 q11EdgeS004G029082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_14cec43740c15b78 : q11EdgeS004G029082P08AtanH2 = N3.frac (15895951017747308549510489257890503665853488269078336123618174753813499769) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanH2_exact : hsum (-q11EdgeS004G029082P08AtanDown ^ 2) 2 4 = q11EdgeS004G029082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge8 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (-603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P08AtanH2 = N3.frac (15895951017747308549510489257890503665853488269078336123618174753813499769) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14cec43740c15b78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P08AtanH3 = N3.frac (13148405516319262109663428853069565371214162198749) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0e61938b4dd784c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-603996534146578129249 : Int) * (13148405516319262109663428853069565371214162198749 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-1134513051630083347837649759152595318773360560446899895256211564015643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH3) = N3.frac (-1134513051630083347837649759152595318773360560446899895256211564015643) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-1134513051630083347837649759152595318773360560446899895256211564015643 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15895951017747308549510489257890503665853488269078336123618174753813499769 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH3)) = N3.frac (15895951017747308549510489257890503665853488269078336123618174753813499769) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15895951017747308549510489257890503665853488269078336123618174753813499769 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15895951017747308549510489257890503665853488269078336123618174753813499769 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH3)) = q11EdgeS004G029082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P08AtanDown ^ 2) 2 3 q11EdgeS004G029082P08AtanH3 q11EdgeS004G029082P08AtanH2 q11EdgeS004G029082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e574505f045505a2 : q11EdgeS004G029082P08AtanH1 = N3.frac (32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanH1_exact : hsum (-q11EdgeS004G029082P08AtanDown ^ 2) 1 5 = q11EdgeS004G029082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge8 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (-603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P08AtanH1 = N3.frac (32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e574505f045505a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P08AtanH2 = N3.frac (15895951017747308549510489257890503665853488269078336123618174753813499769) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14cec43740c15b78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-603996534146578129249 : Int) * (15895951017747308549510489257890503665853488269078336123618174753813499769 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-9601099321683145614548040993802127575814101405756155304554842733143227603475744570781513643481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH2) = N3.frac (-9601099321683145614548040993802127575814101405756155304554842733143227603475744570781513643481) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-9601099321683145614548040993802127575814101405756155304554842733143227603475744570781513643481 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH2)) = N3.frac (32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH2)) = q11EdgeS004G029082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P08AtanDown ^ 2) 1 4 q11EdgeS004G029082P08AtanH2 q11EdgeS004G029082P08AtanH1 q11EdgeS004G029082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a32d52b03d93025 : q11EdgeS004G029082P08AtanH0 = N3.frac (116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanH0_exact : hsum (-q11EdgeS004G029082P08AtanDown ^ 2) 0 6 = q11EdgeS004G029082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge8 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (-603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P08AtanH0 = N3.frac (116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a32d52b03d93025
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P08AtanH1 = N3.frac (32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e574505f045505a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-603996534146578129249 : Int) * (32030204439491968090310777551549479591464753733944035393901069274600152659106132505773649790405159 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-19346132469459488893590055922619848859277154618242163917931574759252248000422631420893609189174352769435375155978395591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH1) = N3.frac (-19346132469459488893590055922619848859277154618242163917931574759252248000422631420893609189174352769435375155978395591) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-19346132469459488893590055922619848859277154618242163917931574759252248000422631420893609189174352769435375155978395591 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH1)) = N3.frac (116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P08AtanDown ^ 2)) * q11EdgeS004G029082P08AtanH1)) = q11EdgeS004G029082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P08AtanDown ^ 2) 0 5 q11EdgeS004G029082P08AtanH1 q11EdgeS004G029082P08AtanH0 q11EdgeS004G029082P08AtanH1_exact hBridge33
theorem q11EdgeS004G029082P08AtanP0_exact : (q11EdgeS004G029082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_218bc2a61c452b55 : q11EdgeS004G029082P08AtanP1 = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanP1_exact : (q11EdgeS004G029082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P08AtanP1 = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_218bc2a61c452b55
  have hBridge2 : q11EdgeS004G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge10 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (603996534146578129249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P08AtanP0 * (q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (603996534146578129249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (603996534146578129249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P08AtanP0 * (q11EdgeS004G029082P08AtanDown ^ 2)) = q11EdgeS004G029082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08AtanDown ^ 2) 0 q11EdgeS004G029082P08AtanP0 q11EdgeS004G029082P08AtanP1 q11EdgeS004G029082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a2b64d118381283 : q11EdgeS004G029082P08AtanP2 = N3.frac (364811813261078520074685193906136549304001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanP2_exact : (q11EdgeS004G029082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P08AtanP2 = N3.frac (364811813261078520074685193906136549304001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a2b64d118381283
  have hBridge2 : q11EdgeS004G029082P08AtanP1 = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_218bc2a61c452b55
  have hBridge3 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge10 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (603996534146578129249 : Int) * (603996534146578129249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (364811813261078520074685193906136549304001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P08AtanP1 * (q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (364811813261078520074685193906136549304001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364811813261078520074685193906136549304001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (364811813261078520074685193906136549304001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P08AtanP1 * (q11EdgeS004G029082P08AtanDown ^ 2)) = q11EdgeS004G029082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08AtanDown ^ 2) 1 q11EdgeS004G029082P08AtanP1 q11EdgeS004G029082P08AtanP2 q11EdgeS004G029082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f3427286fd47a5f : q11EdgeS004G029082P08AtanP3 = N3.frac (220345070825420096342703697757069244595697026630658719570825249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanP3_exact : (q11EdgeS004G029082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P08AtanP3 = N3.frac (220345070825420096342703697757069244595697026630658719570825249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f3427286fd47a5f
  have hBridge2 : q11EdgeS004G029082P08AtanP2 = N3.frac (364811813261078520074685193906136549304001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a2b64d118381283
  have hBridge3 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge10 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (364811813261078520074685193906136549304001 : Int) * (603996534146578129249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (220345070825420096342703697757069244595697026630658719570825249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P08AtanP2 * (q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (220345070825420096342703697757069244595697026630658719570825249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220345070825420096342703697757069244595697026630658719570825249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (220345070825420096342703697757069244595697026630658719570825249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P08AtanP2 * (q11EdgeS004G029082P08AtanDown ^ 2)) = q11EdgeS004G029082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08AtanDown ^ 2) 2 q11EdgeS004G029082P08AtanP2 q11EdgeS004G029082P08AtanP3 q11EdgeS004G029082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_99e6b8bc224a2320 : q11EdgeS004G029082P08AtanP4 = N3.frac (133087659094836025555767595630696252541745162536814438276370106698948235157514608001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanP4_exact : (q11EdgeS004G029082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P08AtanP4 = N3.frac (133087659094836025555767595630696252541745162536814438276370106698948235157514608001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99e6b8bc224a2320
  have hBridge2 : q11EdgeS004G029082P08AtanP3 = N3.frac (220345070825420096342703697757069244595697026630658719570825249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f3427286fd47a5f
  have hBridge3 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge10 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220345070825420096342703697757069244595697026630658719570825249 : Int) * (603996534146578129249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (133087659094836025555767595630696252541745162536814438276370106698948235157514608001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P08AtanP3 * (q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (133087659094836025555767595630696252541745162536814438276370106698948235157514608001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133087659094836025555767595630696252541745162536814438276370106698948235157514608001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (133087659094836025555767595630696252541745162536814438276370106698948235157514608001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P08AtanP3 * (q11EdgeS004G029082P08AtanDown ^ 2)) = q11EdgeS004G029082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08AtanDown ^ 2) 3 q11EdgeS004G029082P08AtanP3 q11EdgeS004G029082P08AtanP4 q11EdgeS004G029082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca5ae6f5cb53d754 : q11EdgeS004G029082P08AtanP5 = N3.frac (80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanP5_exact : (q11EdgeS004G029082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P08AtanP5 = N3.frac (80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca5ae6f5cb53d754
  have hBridge2 : q11EdgeS004G029082P08AtanP4 = N3.frac (133087659094836025555767595630696252541745162536814438276370106698948235157514608001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99e6b8bc224a2320
  have hBridge3 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge10 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133087659094836025555767595630696252541745162536814438276370106698948235157514608001 : Int) * (603996534146578129249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P08AtanP4 * (q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P08AtanP4 * (q11EdgeS004G029082P08AtanDown ^ 2)) = q11EdgeS004G029082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08AtanDown ^ 2) 4 q11EdgeS004G029082P08AtanP4 q11EdgeS004G029082P08AtanP5 q11EdgeS004G029082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_91057be9e5304922 : q11EdgeS004G029082P08AtanP6 = N3.frac (48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanP6_exact : (q11EdgeS004G029082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P08AtanP6 = N3.frac (48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_91057be9e5304922
  have hBridge2 : q11EdgeS004G029082P08AtanP5 = N3.frac (80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca5ae6f5cb53d754
  have hBridge3 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24576340943 : Int) * (-24576340943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (603996534146578129249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P08AtanDown ^ 2) = (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanDown) := pow_two q11EdgeS004G029082P08AtanDown
  have hBridge10 : (q11EdgeS004G029082P08AtanDown ^ 2) = N3.frac (603996534146578129249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80384484830962276830268776772828850231764931460426435322426178001778025762834122432251290619176147521249 : Int) * (603996534146578129249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P08AtanP5 * (q11EdgeS004G029082P08AtanDown ^ 2)) = N3.frac (48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P08AtanP5 * (q11EdgeS004G029082P08AtanDown ^ 2)) = q11EdgeS004G029082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P08AtanDown ^ 2) 5 q11EdgeS004G029082P08AtanP5 q11EdgeS004G029082P08AtanP6 q11EdgeS004G029082P08AtanP5_exact hBridge19
def q11EdgeS004G029082P08AtanSeries : QI := ⟨((-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571 : Rat) / (585 * 2 ^ 520)), ((-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS004G029082P08AtanShifted : QI := ⟨((118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Rat) / (55789947509765625 * 2 ^ 520)), ((118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS004G029082P08AtanPositive : QI := ⟨((118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Rat) / (55789947509765625 * 2 ^ 520)), ((118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS004G029082P08AtanValue : QI := ⟨((682964702331 : Rat) / 1099511627776), ((682964702333 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6b349c90daa47658 : q11EdgeS004G029082P08AtanSeries.lo = N3.frac (-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e134afbd25116798 : q11EdgeS004G029082P08AtanSeries.hi = N3.frac (-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanSeries_exact : atser q11EdgeS004G029082P08AtanRatio = q11EdgeS004G029082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P08AtanRatio q11EdgeS004G029082P08AtanDown q11EdgeS004G029082P08AtanUp q11EdgeS004G029082P08AtanH0 q11EdgeS004G029082P08AtanP6 q11EdgeS004G029082P08AtanSeries
    q11EdgeS004G029082P08AtanDown_exact q11EdgeS004G029082P08AtanUp_exact q11EdgeS004G029082P08AtanH0_exact q11EdgeS004G029082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P08AtanDown = N3.frac (-24576340943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082P08AtanUp = N3.frac (-12288170471) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G029082P08AtanH0 = N3.frac (116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a32d52b03d93025
  have hBridge7 : q11EdgeS004G029082P08AtanP6 = N3.frac (48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_91057be9e5304922
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24576340943 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24576340942 rfl
  have hBridge11 : q11EdgeS004G029082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (-24576340943 : Int) * (116181898381441427045622772684212914495977483522696815913461739469569890742757431126913147288417028061846207363617658806329 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (-2855325946027284374857686477252203860256849637104961626709743692589989608461266135321858210909312836414730882199744756719787910228247 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanH0) = N3.frac (-2855325946027284374857686477252203860256849637104961626709743692589989608461266135321858210909312836414730882199744756719787910228247) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G029082P08AtanDown) = N3.frac (24576340943) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24576340943) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24576340943 : Int) * (48551950237059398497397915989478785712407951625472828825712596349287896705520215978084181169431126960731749940233526895912001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1193229282473541451214553081695101838533774964651871284803391092809836464698231298056393052374919825543662859296199030033293809501356943 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G029082P08AtanDown) * q11EdgeS004G029082P08AtanP6) = N3.frac (1193229282473541451214553081695101838533774964651871284803391092809836464698231298056393052374919825543662859296199030033293809501356943) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1193229282473541451214553081695101838533774964651871284803391092809836464698231298056393052374919825543662859296199030033293809501356943 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1193229282473541451214553081695101838533774964651871284803391092809836464698231298056393052374919825543662859296199030033293809501356943 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G029082P08AtanDown) * q11EdgeS004G029082P08AtanP6) / (13 : Rat)) = N3.frac (1193229282473541451214553081695101838533774964651871284803391092809836464698231298056393052374919825543662859296199030033293809501356943) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt33 : ((-2855325946027284374857686477252203860256849637104961626709743692589989608461266135321858210909312836414730882199744756719787910228247 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1193229282473541451214553081695101838533774964651871284803391092809836464698231298056393052374919825543662859296199030033293809501356943 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanH0) - (((-q11EdgeS004G029082P08AtanDown) * q11EdgeS004G029082P08AtanP6) / (13 : Rat))) = N3.frac (-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt38 : ((-2855325946027284374857686477252203860256849637104961626709743692589989608461266135321858210909312836414730882199744756719787910228247 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1193229282473541451214553081695101838533774964651871284803391092809836464698231298056393052374919825543662859296199030033293809501356943 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-44874404374383365456226269327301628222734915486885617258921343069929365542132456344778085747412241551969697192709689825407547196681851700490955959399606132701 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanH0) + (((-q11EdgeS004G029082P08AtanDown) * q11EdgeS004G029082P08AtanP6) / (13 : Rat))) = N3.frac (-44874404374383365456226269327301628222734915486885617258921343069929365542132456344778085747412241551969697192709689825407547196681851700490955959399606132701) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12288170471 : Int) * 1099511627776 - (-24576340943 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G029082P08AtanUp - q11EdgeS004G029082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt48 : ((-44874404374383365456226269327301628222734915486885617258921343069929365542132456344778085747412241551969697192709689825407547196681851700490955959399606132701 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanH0) + (((-q11EdgeS004G029082P08AtanDown) * q11EdgeS004G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P08AtanUp - q11EdgeS004G029082P08AtanDown)) = N3.frac (-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G029082P08AtanSeries.lo = N3.frac (-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b349c90daa47658
  have hBridge53 : q11EdgeS004G029082P08AtanSeries.hi = N3.frac (-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e134afbd25116798
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt56 : (-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanH0) - (((-q11EdgeS004G029082P08AtanDown) * q11EdgeS004G029082P08AtanP6) / (13 : Rat))) = q11EdgeS004G029082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt60 : (-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G029082P08AtanDown * q11EdgeS004G029082P08AtanH0) + (((-q11EdgeS004G029082P08AtanDown) * q11EdgeS004G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P08AtanUp - q11EdgeS004G029082P08AtanDown)) = q11EdgeS004G029082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d1c22af63442d6fe : q11EdgeS004G029082P08AtanShifted.lo = N3.frac (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbd3bb1636b81f02 : q11EdgeS004G029082P08AtanShifted.hi = N3.frac (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanShifted_exact : atanS q11EdgeS004G029082P08AtanReduced = q11EdgeS004G029082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P08AtanReduced q11EdgeS004G029082P08AtanRatio q11EdgeS004G029082P08AtanIndex q11EdgeS004G029082P08AtanSeries q11EdgeS004G029082P08AtanShifted
    q11EdgeS004G029082P08AtanIndex_exact q11EdgeS004G029082P08AtanRatio_exact q11EdgeS004G029082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P08AtanSeries.lo = N3.frac (-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b349c90daa47658
  have hBridge9 : q11EdgeS004G029082P08AtanSeries.hi = N3.frac (-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e134afbd25116798
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((643501108793284386802 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-44874404374383365456333659962724246953344225264238176424389382816748033957764761543130971029235082368794772567423432609706476854018509613193952402254728257571 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G029082P08AtanSeries.lo) = N3.frac (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((643501108793284386803 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-44874404372557142554291413871943393843305913198022687345462334946676758720751613877568522859641862481677554389581191070701524322288014634718572312495426379741 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G029082P08AtanSeries.hi) = N3.frac (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P08AtanShifted.lo = N3.frac (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1c22af63442d6fe
  have hBridge21 : q11EdgeS004G029082P08AtanShifted.hi = N3.frac (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbd3bb1636b81f02
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G029082P08AtanSeries.lo) = q11EdgeS004G029082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G029082P08AtanSeries.hi) = q11EdgeS004G029082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c41c8b4c515a86cc : q11EdgeS004G029082P08AtanPositive.lo = N3.frac (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a506890521ee62b : q11EdgeS004G029082P08AtanPositive.hi = N3.frac (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P08AtanPositive_exact : atanP q11EdgeS004G029082P08AtanMagnitude = q11EdgeS004G029082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P08AtanMagnitude q11EdgeS004G029082P08AtanReduced q11EdgeS004G029082P08AtanShifted q11EdgeS004G029082P08AtanPositive
    q11EdgeS004G029082P08AtanReduced_exact q11EdgeS004G029082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P08AtanMagnitude = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hInt5 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (253861834046200850671 : Int) * 1 ≤ (1 : Int) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100866828866299149329 rfl
  have hBridge8 : q11EdgeS004G029082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P08AtanShifted.lo = N3.frac (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1c22af63442d6fe
  have hBridge10 : q11EdgeS004G029082P08AtanShifted.hi = N3.frac (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbd3bb1636b81f02
  have hBridge11 : q11EdgeS004G029082P08AtanPositive.lo = N3.frac (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c41c8b4c515a86cc
  have hBridge12 : q11EdgeS004G029082P08AtanPositive.hi = N3.frac (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a506890521ee62b
  have hInt13 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt14 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt15 : (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G029082P08AtanShifted.lo = q11EdgeS004G029082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt19 : (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G029082P08AtanShifted.hi = q11EdgeS004G029082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G029082P08AtanValue_exact : atanI q11EdgeS004G029082P08AtanArgument = q11EdgeS004G029082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P08AtanArgument q11EdgeS004G029082P08AtanMagnitude q11EdgeS004G029082P08AtanPositive q11EdgeS004G029082P08AtanValue
    q11EdgeS004G029082P08AtanMagnitude_exact q11EdgeS004G029082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P08AtanArgument = N3.frac (253861834046200850671) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (0 : Int) * 354728662912500000000 ≤ (253861834046200850671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253861834046200850671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P08AtanPositive.lo = N3.frac (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c41c8b4c515a86cc
  have hBridge10 : q11EdgeS004G029082P08AtanPositive.hi = N3.frac (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a506890521ee62b
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (682964702331 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) ≤ (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187025197574504363876406795609917164807178653936942526610476209345520629163944566783268892155671315161222401085612480382346330268082095871716341100575011482490641429238382592 rfl
  have hInt13 : (118946626721551625375435266004962344697308244987759954042109287669919163512416498888016321605965982662111520146861792046727980717397474504445443107688966247338293385366787917 : Int) * 1099511627776 < ((682964702331 : Int)+1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4468152987419935519364801654497385597494905756576763574296335688103197925728894677402408245394078032104469935849783771692879239852199621903377763403484517509358570761617407 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P08AtanPositive.lo) = N3.frac (682964702331) 1099511627776 := root129_rdn_cert (682964702331 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((682964702333 : Int)-1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) < (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187025197796314253753919172132189127876606312881025876303019113033641995528986069285961237720919442882468248579132225437139448906893962529438728046789121992955131097658687487 rfl
  have hInt17 : (118946626721725787563397817065292645643703214741973935345799087712583042150613542137849831008311357177870327030934641033957882193572067774694927958691584941276088824445610163 : Int) * 1099511627776 ≤ (682964702333 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4468152765610045641852425132225422528067246812493413881753431999981831560687392174710062680145950310858622442330038716899760601040332964180990817189374007044868902341312512 rfl
  have hBridge18 : (rup q11EdgeS004G029082P08AtanPositive.hi) = N3.frac (682964702333) 1099511627776 := root129_rup_cert (682964702333 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P08AtanValue.lo = N3.frac (682964702331) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082P08AtanValue.hi = N3.frac (682964702333) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (682964702331 : Int) * 1099511627776 = (682964702331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P08AtanPositive.lo) = q11EdgeS004G029082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (682964702333 : Int) * 1099511627776 = (682964702333 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P08AtanPositive.hi) = q11EdgeS004G029082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P08 : EV := ⟨⟨((-13073378309 : Rat) / 1099511627776), ((-13073378305 : Rat) / 1099511627776)⟩, ⟨((250274909367 : Rat) / 2199023255552), ((250274909371 : Rat) / 2199023255552)⟩, ⟨((682964702331 : Rat) / 1099511627776), ((682964702333 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082P08AtU_exact : edge q11EdgeS004G029082P08U q11EdgeS004G029082Y = q11EdgeS004G029082P08 := by
  refine q11Edge082_exact q11EdgeS004G029082P08U q11EdgeS004G029082Y q11EdgeS004G029082P08LogArgument q11EdgeS004G029082P08AtanArgument q11EdgeS004G029082P08LogValue q11EdgeS004G029082P08AtanValue q11EdgeS004G029082P08
    q11EdgeS004G029082P08LogArgument_exact q11EdgeS004G029082P08AtanArgument_exact q11EdgeS004G029082P08LogValue_exact q11EdgeS004G029082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P08U = N3.frac (253861834046200850671) (389284149374231645000) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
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
  have hInt17 : 0 < (389284149374231645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389284149374231644999 rfl
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (253861834046200850671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253861834046200850671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P08LogValue.lo = N3.frac (250274909367) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G029082P08LogValue.hi = N3.frac (250274909371) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (250274909367 : Int) * (2199023255552 : Int) = (250274909367 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.lo) = N3.frac (250274909367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (250274909371 : Int) * (2199023255552 : Int) = (250274909371 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.hi) = N3.frac (250274909371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P08AtanValue.lo = N3.frac (682964702331) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082P08AtanValue.hi = N3.frac (682964702333) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((250274909367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1948748346185 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1948748346185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (253861834046200850671 : Int) * (-1948748346185 : Int) * (171208979498342787113296068608000 : Int) = (-98942565851404966925490279508027 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.lo) - (1 : Rat))) = N3.frac (-98942565851404966925490279508027) (171208979498342787113296068608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (682964702331 : Int) * (2675140304661606048645251072 : Int) = (1514169722964432512493984375 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P08AtanValue.lo) = N3.frac (1514169722964432512493984375) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-98942565851404966925490279508027 : Int) * 2675140304661606048645251072 + (1514169722964432512493984375 : Int) * 171208979498342787113296068608000) * (171208979498342787113296068608000 : Int) = (-2035703581681286125875279508027 : Int) * 171208979498342787113296068608000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P08AtanValue.lo)) = N3.frac (-2035703581681286125875279508027) (171208979498342787113296068608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((250274909371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1948748346181 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1948748346181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (253861834046200850671 : Int) * (-1948748346181 : Int) * (856044897491713935566480343040000 : Int) = (-494712829256009387291266594137451 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.hi) - (1 : Rat))) = N3.frac (-494712829256009387291266594137451) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (682964702333 : Int) * (2675140304661606048645251072 : Int) = (1514169722968866620780390625 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P08AtanValue.hi) = N3.frac (1514169722968866620780390625) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-494712829256009387291266594137451 : Int) * 2675140304661606048645251072 + (1514169722968866620780390625 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (-10178517905972068641541594137451 : Int) * 856044897491713935566480343040000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P08AtanValue.hi)) = N3.frac (-10178517905972068641541594137451) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171208979498342787113296068608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-13073378309 : Int) * 171208979498342787113296068608000 ≤ (-2035703581681286125875279508027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115836011395236144205059795714048 rfl
  have hInt80 : (-2035703581681286125875279508027 : Int) * 1099511627776 < ((-13073378309 : Int)+1) * 171208979498342787113296068608000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55372968103106642908236272893951 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P08AtanValue.lo))) = N3.frac (-13073378309) 1099511627776 := root129_rdn_cert (-13073378309 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-13073378305 : Int)-1) * 856044897491713935566480343040000 < (-10178517905972068641541594137451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687654676341302713395886396801023 rfl
  have hInt84 : (-10178517905972068641541594137451 : Int) * 1099511627776 ≤ (-13073378305 : Int) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168390221150411222170593946238976 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P08AtanValue.hi))) = N3.frac (-13073378305) 1099511627776 := root129_rup_cert (-13073378305 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P08.g.lo = N3.frac (-13073378309) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-13073378309 : Int) * 1099511627776 = (-13073378309 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P08AtanValue.lo))) = q11EdgeS004G029082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P08.g.hi = N3.frac (-13073378305) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-13073378305 : Int) * 1099511627776 = (-13073378305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P08AtanValue.hi))) = q11EdgeS004G029082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P08.l.lo = N3.frac (250274909367) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (250274909367 : Int) * 2199023255552 = (250274909367 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.lo) = q11EdgeS004G029082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P08.l.hi = N3.frac (250274909371) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250274909371 : Int) * 2199023255552 = (250274909371 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P08LogValue.hi) = q11EdgeS004G029082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P08.a.lo = N3.frac (682964702331) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (682964702331 : Int) * 1099511627776 = (682964702331 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082P08AtanValue.lo = q11EdgeS004G029082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P08.a.hi = N3.frac (682964702333) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (682964702333 : Int) * 1099511627776 = (682964702333 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082P08AtanValue.hi = q11EdgeS004G029082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P08_exact : edge (q11EdgeS004G029082X - pinnedEdge 8) q11EdgeS004G029082Y = q11EdgeS004G029082P08 := by
  rw [q11EdgeS004G029082P08U_exact]
  exact q11EdgeS004G029082P08AtU_exact

end Li2Lean.P0.Q11Data
end
