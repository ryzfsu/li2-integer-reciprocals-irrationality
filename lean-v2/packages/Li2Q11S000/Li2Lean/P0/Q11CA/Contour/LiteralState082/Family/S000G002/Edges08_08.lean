/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082P08U : Rat := ((1445493564817528682879 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082P08LogArgument : Rat := ((2089481772643283005242961128841872547728641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082P08AtanArgument : Rat := ((1445493564817528682879 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082P08U_exact : q11EdgeS000G002082X - pinnedEdge 8 = q11EdgeS000G002082P08U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (40 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (1445493564817528682879 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 8) = N3.frac (1445493564817528682879) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P08U = N3.frac (1445493564817528682879) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1445493564817528682879 : Int) * 1250004595902350605000 = (1445493564817528682879 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 8) = q11EdgeS000G002082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P08LogArgument_exact : q11EdgeS000G002082P08U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P08LogArgument := by
  have hBridge1 : q11EdgeS000G002082P08U = N3.frac (1445493564817528682879) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1445493564817528682879 : Int) * (1445493564817528682879 : Int) * (1562511489776998830916296564343866025000000 : Int) = (2089451645928886995642336128841872547728641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082P08U * q11EdgeS000G002082P08U) = N3.frac (2089451645928886995642336128841872547728641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08U ^ 2) = (q11EdgeS000G002082P08U * q11EdgeS000G002082P08U) := pow_two q11EdgeS000G002082P08U
  have hBridge8 : (q11EdgeS000G002082P08U ^ 2) = N3.frac (2089451645928886995642336128841872547728641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2089451645928886995642336128841872547728641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (2089481772643283005242961128841872547728641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P08U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (2089481772643283005242961128841872547728641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P08LogArgument = N3.frac (2089481772643283005242961128841872547728641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2089481772643283005242961128841872547728641 : Int) * 1562511489776998830916296564343866025000000 = (2089481772643283005242961128841872547728641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082P08U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P08AtanArgument_exact : q11EdgeS000G002082P08U / q11EdgeS000G002082Y = q11EdgeS000G002082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P08U = N3.frac (1445493564817528682879) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1445493564817528682879 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (1445493564817528682879 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P08U / q11EdgeS000G002082Y) = N3.frac (1445493564817528682879) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P08AtanArgument = N3.frac (1445493564817528682879) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1445493564817528682879 : Int) * 5488780775000000000 = (1445493564817528682879 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P08U / q11EdgeS000G002082Y) = q11EdgeS000G002082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P08LogK : Int := 1
def q11EdgeS000G002082P08LogDown : Rat := ((367582817803 : Rat) / 549755813888)
def q11EdgeS000G002082P08LogUp : Rat := ((735165635607 : Rat) / 1099511627776)
def q11EdgeS000G002082P08LogY : Rat := ((-182172996085 : Rat) / 917338631691)
theorem q11EdgeS000G002082P08LogK_exact : logRed q11EdgeS000G002082P08LogArgument = q11EdgeS000G002082P08LogK := by
  have hBridge1 : q11EdgeS000G002082P08LogArgument = N3.frac (2089481772643283005242961128841872547728641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-425789561617600405328953126253357616263039 : Int) * 2089481772643283005242961128841872547728641 + (569390710918052106172504897824233522185514 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P08LogArgument.num = (2089481772643283005242961128841872547728641 : Int) ∧ q11EdgeS000G002082P08LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (-425789561617600405328953126253357616263039) (569390710918052106172504897824233522185514) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2089481772643283005242961128841872547728641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2089481772643283005242961128841872547728641 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2089481772643283005242961128841872547728641 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2089481772643283005242961128841872547728641 : Int) * 1 * (1562511489776998830916296564343866025000000 : Int) = (2089481772643283005242961128841872547728641 : Int) * 1562511489776998830916296564343866025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P08LogArgument / pow2z (0 : Int)) = N3.frac (2089481772643283005242961128841872547728641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt41 : (4 : Int) * 1562511489776998830916296564343866025000000 < (2089481772643283005242961128841872547728641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18399358821853692063697129150153543185922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G002082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2089481772643283005242961128841872547728641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G002082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G002082P08LogDown_exact : rdn (q11EdgeS000G002082P08LogArgument / pow2z q11EdgeS000G002082P08LogK) = q11EdgeS000G002082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogArgument = N3.frac (2089481772643283005242961128841872547728641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125022979553997661832593128687732050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089481772643283005242961128841872547728641 : Int) * 1 * (3125022979553997661832593128687732050000000 : Int) = (2089481772643283005242961128841872547728641 : Int) * 1562511489776998830916296564343866025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P08LogArgument / pow2z q11EdgeS000G002082P08LogK) = N3.frac (2089481772643283005242961128841872547728641) (3125022979553997661832593128687732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125022979553997661832593128687732050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735165635606 : Int) * 3125022979553997661832593128687732050000000 ≤ (2089481772643283005242961128841872547728641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127409827929158920317061428178945146332416 rfl
  have hInt18 : (2089481772643283005242961128841872547728641 : Int) * 1099511627776 < ((735165635606 : Int)+1) * 3125022979553997661832593128687732050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2997613151624838741515531700508786903667583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P08LogArgument / pow2z q11EdgeS000G002082P08LogK)) = N3.frac (735165635606) 1099511627776 := root129_rdn_cert (735165635606 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P08LogDown = N3.frac (367582817803) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735165635606 : Int) * 549755813888 = (367582817803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P08LogArgument / pow2z q11EdgeS000G002082P08LogK)) = q11EdgeS000G002082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P08LogUp_exact : rup (q11EdgeS000G002082P08LogArgument / pow2z q11EdgeS000G002082P08LogK) = q11EdgeS000G002082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogArgument = N3.frac (2089481772643283005242961128841872547728641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125022979553997661832593128687732050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089481772643283005242961128841872547728641 : Int) * 1 * (3125022979553997661832593128687732050000000 : Int) = (2089481772643283005242961128841872547728641 : Int) * 1562511489776998830916296564343866025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P08LogArgument / pow2z q11EdgeS000G002082P08LogK) = N3.frac (2089481772643283005242961128841872547728641) (3125022979553997661832593128687732050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125022979553997661832593128687732050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735165635607 : Int)-1) * 3125022979553997661832593128687732050000000 < (2089481772643283005242961128841872547728641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127409827929158920317061428178945146332415 rfl
  have hInt18 : (2089481772643283005242961128841872547728641 : Int) * 1099511627776 ≤ (735165635607 : Int) * 3125022979553997661832593128687732050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2997613151624838741515531700508786903667584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P08LogArgument / pow2z q11EdgeS000G002082P08LogK)) = N3.frac (735165635607) 1099511627776 := root129_rup_cert (735165635607 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P08LogUp = N3.frac (735165635607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735165635607 : Int) * 1099511627776 = (735165635607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P08LogArgument / pow2z q11EdgeS000G002082P08LogK)) = q11EdgeS000G002082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P08LogY_exact : logCoordinate q11EdgeS000G002082P08LogDown = q11EdgeS000G002082P08LogY := by
  have hBridge1 : q11EdgeS000G002082P08LogDown = N3.frac (367582817803) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367582817803 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182172996085 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P08LogDown - (1 : Rat)) = N3.frac (-182172996085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367582817803 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917338631691 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P08LogDown + (1 : Rat)) = N3.frac (917338631691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182172996085 : Int) * 549755813888 * (917338631691 : Int) = (-182172996085 : Int) * 549755813888 * (917338631691 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P08LogDown - (1 : Rat)) / (q11EdgeS000G002082P08LogDown + (1 : Rat))) = N3.frac (-182172996085) (917338631691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P08LogDown = ((q11EdgeS000G002082P08LogDown - (1 : Rat)) / (q11EdgeS000G002082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P08LogDown = N3.frac (-182172996085) (917338631691) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt23 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182172996085 : Int) * 917338631691 = (-182172996085 : Int) * 917338631691 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P08LogDown = q11EdgeS000G002082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P08LogH0 : Rat := ((10976792361642636515091721993423418334164852179731279771149164561655392865134578200182328258356338584932887046236791012884 : Rat) / 10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959)
def q11EdgeS000G002082P08LogH1 : Rat := ((4394749317308254517696332074151662700780783818126771479206962658349425620064628299236415474179493 : Rat) / 12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239)
def q11EdgeS000G002082P08LogH2 : Rat := ((15739426939455709085971922040636526564040236896884711329057137438189203744 : Rat) / 76474663423270169878561383066468728419399096087172544724893261685896410595)
def q11EdgeS000G002082P08LogH3 : Rat := ((2678725091573412256871544567404464201701828339757 : Rat) / 18175576858481925513342141387248187226258095073599)
def q11EdgeS000G002082P08LogH4 : Rat := ((353899808209005424913308 : Rat) / 3085537272373292548238097)
def q11EdgeS000G002082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P08LogP1 : Rat := ((33187000502585425327225 : Rat) / 841510165192716149519481)
def q11EdgeS000G002082P08LogP2 : Rat := ((1101377002358605273261341901347656498326200625 : Rat) / 708139358122672422597745768334344956867198509361)
def q11EdgeS000G002082P08LogP3 : Rat := ((36551399130811062379747876946111942312014237775647227415681624515625 : Rat) / 595906468233274051001777010907548533138174774705240608245921519630361641)
def q11EdgeS000G002082P08LogP4 : Rat := ((1213031301324427205660532753617365044531188167211043157817801469718211787972229347750390625 : Rat) / 501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321)
def q11EdgeS000G002082P08LogP5 : Rat := ((40256870406705618185630578108646445808328070293526296747950615556373716148316562990366840927690614499262197265625 : Rat) / 421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401)
def q11EdgeS000G002082P08LogP6 : Rat := ((1336004778419855686423642380238768499563719731751122187706178480013394969574017540626736461552945401460585819840711803699051015869140625 : Rat) / 355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881)
theorem q11EdgeS000G002082P08LogH6_exact : hsum (q11EdgeS000G002082P08LogY ^ 2) 6 0 = q11EdgeS000G002082P08LogH6 := by
  have hBridge1 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt2 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge6 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge8 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P08LogH5_exact : hsum (q11EdgeS000G002082P08LogY ^ 2) 5 1 = q11EdgeS000G002082P08LogH5 := by
  have hBridge1 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt2 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge6 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge8 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187000502585425327225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841510165192716149519481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH6)) = q11EdgeS000G002082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 5 0 q11EdgeS000G002082P08LogH6 q11EdgeS000G002082P08LogH5 q11EdgeS000G002082P08LogH6_exact hBridge32
theorem q11EdgeS000G002082P08LogH4_exact : hsum (q11EdgeS000G002082P08LogY ^ 2) 4 2 = q11EdgeS000G002082P08LogH4 := by
  have hBridge1 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt2 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge6 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge8 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogH4 = N3.frac (353899808209005424913308) (3085537272373292548238097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9256611817119877644714291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187000502585425327225 : Int) * (1 : Int) * (9256611817119877644714291 : Int) = (33187000502585425327225 : Int) * 841510165192716149519481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH5) = N3.frac (33187000502585425327225) (9256611817119877644714291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9256611817119877644714291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3085537272373292548238097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9256611817119877644714291 + (33187000502585425327225 : Int) * 9) * (3085537272373292548238097 : Int) = (353899808209005424913308 : Int) * 9 * 9256611817119877644714291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH5)) = N3.frac (353899808209005424913308) (3085537272373292548238097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3085537272373292548238097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3085537272373292548238097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353899808209005424913308 : Int) * 3085537272373292548238097 = (353899808209005424913308 : Int) * 3085537272373292548238097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH5)) = q11EdgeS000G002082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 4 1 q11EdgeS000G002082P08LogH5 q11EdgeS000G002082P08LogH4 q11EdgeS000G002082P08LogH5_exact hBridge32
theorem q11EdgeS000G002082P08LogH3_exact : hsum (q11EdgeS000G002082P08LogY ^ 2) 3 3 = q11EdgeS000G002082P08LogH3 := by
  have hBridge1 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt2 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge6 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge8 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogH3 = N3.frac (2678725091573412256871544567404464201701828339757) (18175576858481925513342141387248187226258095073599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P08LogH4 = N3.frac (353899808209005424913308) (3085537272373292548238097) := rfl
  have hInt19 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3085537272373292548238097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2596510979783132216191734483892598175179727867657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187000502585425327225 : Int) * (353899808209005424913308 : Int) * (2596510979783132216191734483892598175179727867657 : Int) = (11744873112897148668544297644552289503157210300 : Int) * 841510165192716149519481 * 3085537272373292548238097 := rfl
  have hBridge23 : ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH4) = N3.frac (11744873112897148668544297644552289503157210300) (2596510979783132216191734483892598175179727867657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2596510979783132216191734483892598175179727867657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18175576858481925513342141387248187226258095073599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2596510979783132216191734483892598175179727867657 + (11744873112897148668544297644552289503157210300 : Int) * 7) * (18175576858481925513342141387248187226258095073599 : Int) = (2678725091573412256871544567404464201701828339757 : Int) * 7 * 2596510979783132216191734483892598175179727867657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH4)) = N3.frac (2678725091573412256871544567404464201701828339757) (18175576858481925513342141387248187226258095073599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18175576858481925513342141387248187226258095073599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18175576858481925513342141387248187226258095073599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2678725091573412256871544567404464201701828339757 : Int) * 18175576858481925513342141387248187226258095073599 = (2678725091573412256871544567404464201701828339757 : Int) * 18175576858481925513342141387248187226258095073599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH4)) = q11EdgeS000G002082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 3 2 q11EdgeS000G002082P08LogH4 q11EdgeS000G002082P08LogH3 q11EdgeS000G002082P08LogH4_exact hBridge32
theorem q11EdgeS000G002082P08LogH2_exact : hsum (q11EdgeS000G002082P08LogY ^ 2) 2 4 = q11EdgeS000G002082P08LogH2 := by
  have hBridge1 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt2 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge6 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge8 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogH2 = N3.frac (15739426939455709085971922040636526564040236896884711329057137438189203744) (76474663423270169878561383066468728419399096087172544724893261685896410595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P08LogH3 = N3.frac (2678725091573412256871544567404464201701828339757) (18175576858481925513342141387248187226258095073599) := rfl
  have hInt19 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18175576858481925513342141387248187226258095073599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15294932684654033975712276613293745683879819217434508944978652337179282119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187000502585425327225 : Int) * (2678725091573412256871544567404464201701828339757 : Int) * (15294932684654033975712276613293745683879819217434508944978652337179282119 : Int) = (88898850960335022051929085468556176032083535890040476815697020201984325 : Int) * 841510165192716149519481 * 18175576858481925513342141387248187226258095073599 := rfl
  have hBridge23 : ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH3) = N3.frac (88898850960335022051929085468556176032083535890040476815697020201984325) (15294932684654033975712276613293745683879819217434508944978652337179282119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15294932684654033975712276613293745683879819217434508944978652337179282119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76474663423270169878561383066468728419399096087172544724893261685896410595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15294932684654033975712276613293745683879819217434508944978652337179282119 + (88898850960335022051929085468556176032083535890040476815697020201984325 : Int) * 5) * (76474663423270169878561383066468728419399096087172544724893261685896410595 : Int) = (15739426939455709085971922040636526564040236896884711329057137438189203744 : Int) * 5 * 15294932684654033975712276613293745683879819217434508944978652337179282119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH3)) = N3.frac (15739426939455709085971922040636526564040236896884711329057137438189203744) (76474663423270169878561383066468728419399096087172544724893261685896410595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76474663423270169878561383066468728419399096087172544724893261685896410595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76474663423270169878561383066468728419399096087172544724893261685896410595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15739426939455709085971922040636526564040236896884711329057137438189203744 : Int) * 76474663423270169878561383066468728419399096087172544724893261685896410595 = (15739426939455709085971922040636526564040236896884711329057137438189203744 : Int) * 76474663423270169878561383066468728419399096087172544724893261685896410595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH3)) = q11EdgeS000G002082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 2 3 q11EdgeS000G002082P08LogH3 q11EdgeS000G002082P08LogH2 q11EdgeS000G002082P08LogH3_exact hBridge32
theorem q11EdgeS000G002082P08LogH1_exact : hsum (q11EdgeS000G002082P08LogY ^ 2) 1 5 = q11EdgeS000G002082P08LogH1 := by
  have hBridge1 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt2 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge6 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge8 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogH1 = N3.frac (4394749317308254517696332074151662700780783818126771479206962658349425620064628299236415474179493) (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P08LogH2 = N3.frac (15739426939455709085971922040636526564040236896884711329057137438189203744) (76474663423270169878561383066468728419399096087172544724893261685896410595) := rfl
  have hInt19 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76474663423270169878561383066468728419399096087172544724893261685896410595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187000502585425327225 : Int) * (15739426939455709085971922040636526564040236896884711329057137438189203744 : Int) * (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 : Int) = (104468873950024640041856195335111757919628301071230499543393911612156207591716398460258679026080 : Int) * 841510165192716149519481 * 76474663423270169878561383066468728419399096087172544724893261685896410595 := rfl
  have hBridge23 : ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH2) = N3.frac (104468873950024640041856195335111757919628301071230499543393911612156207591716398460258679026080) (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 + (104468873950024640041856195335111757919628301071230499543393911612156207591716398460258679026080 : Int) * 3) * (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 : Int) = (4394749317308254517696332074151662700780783818126771479206962658349425620064628299236415474179493 : Int) * 3 * 12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH2)) = N3.frac (4394749317308254517696332074151662700780783818126771479206962658349425620064628299236415474179493) (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4394749317308254517696332074151662700780783818126771479206962658349425620064628299236415474179493 : Int) * 12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 = (4394749317308254517696332074151662700780783818126771479206962658349425620064628299236415474179493 : Int) * 12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH2)) = q11EdgeS000G002082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 1 4 q11EdgeS000G002082P08LogH2 q11EdgeS000G002082P08LogH1 q11EdgeS000G002082P08LogH2_exact hBridge32
theorem q11EdgeS000G002082P08LogH0_exact : hsum (q11EdgeS000G002082P08LogY ^ 2) 0 6 = q11EdgeS000G002082P08LogH0 := by
  have hBridge1 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt2 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge6 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge8 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P08LogH0 = N3.frac (10976792361642636515091721993423418334164852179731279771149164561655392865134578200182328258356338584932887046236791012884) (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P08LogH1 = N3.frac (4394749317308254517696332074151662700780783818126771479206962658349425620064628299236415474179493) (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239) := rfl
  have hInt19 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187000502585425327225 : Int) * (4394749317308254517696332074151662700780783818126771479206962658349425620064628299236415474179493 : Int) * (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 : Int) = (145848547802245997524688970685645891032639048465009059409799602384285175942259049011219460106003875975713069227909596925 : Int) * 841510165192716149519481 * 12870841330074689632963427636449652828583466551166622938990706240211808237418735702328470385460239 := rfl
  have hBridge23 : ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH1) = N3.frac (145848547802245997524688970685645891032639048465009059409799602384285175942259049011219460106003875975713069227909596925) (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 + (145848547802245997524688970685645891032639048465009059409799602384285175942259049011219460106003875975713069227909596925 : Int) * 1) * (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 : Int) = (10976792361642636515091721993423418334164852179731279771149164561655392865134578200182328258356338584932887046236791012884 : Int) * 1 * 10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH1)) = N3.frac (10976792361642636515091721993423418334164852179731279771149164561655392865134578200182328258356338584932887046236791012884) (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10976792361642636515091721993423418334164852179731279771149164561655392865134578200182328258356338584932887046236791012884 : Int) * 10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 = (10976792361642636515091721993423418334164852179731279771149164561655392865134578200182328258356338584932887046236791012884 : Int) * 10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P08LogY ^ 2) * q11EdgeS000G002082P08LogH1)) = q11EdgeS000G002082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 0 5 q11EdgeS000G002082P08LogH1 q11EdgeS000G002082P08LogH0 q11EdgeS000G002082P08LogH1_exact hBridge32
theorem q11EdgeS000G002082P08LogP0_exact : (q11EdgeS000G002082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P08LogP0 := by
  have hBridge1 : q11EdgeS000G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P08LogP1_exact : (q11EdgeS000G002082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P08LogP1 := by
  have hBridge1 : q11EdgeS000G002082P08LogP1 = N3.frac (33187000502585425327225) (841510165192716149519481) := rfl
  have hBridge2 : q11EdgeS000G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt4 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge8 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge10 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33187000502585425327225 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 1 * 841510165192716149519481 := rfl
  have hBridge15 : (q11EdgeS000G002082P08LogP0 * (q11EdgeS000G002082P08LogY ^ 2)) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33187000502585425327225 : Int) * 841510165192716149519481 = (33187000502585425327225 : Int) * 841510165192716149519481 := rfl
  have hBridge19 : (q11EdgeS000G002082P08LogP0 * (q11EdgeS000G002082P08LogY ^ 2)) = q11EdgeS000G002082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 0 q11EdgeS000G002082P08LogP0 q11EdgeS000G002082P08LogP1 q11EdgeS000G002082P08LogP0_exact hBridge19
theorem q11EdgeS000G002082P08LogP2_exact : (q11EdgeS000G002082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P08LogP2 := by
  have hBridge1 : q11EdgeS000G002082P08LogP2 = N3.frac (1101377002358605273261341901347656498326200625) (708139358122672422597745768334344956867198509361) := rfl
  have hBridge2 : q11EdgeS000G002082P08LogP1 = N3.frac (33187000502585425327225) (841510165192716149519481) := rfl
  have hBridge3 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt4 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge8 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge10 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge9.trans hBridge8
  have hInt11 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708139358122672422597745768334344956867198509361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33187000502585425327225 : Int) * (33187000502585425327225 : Int) * (708139358122672422597745768334344956867198509361 : Int) = (1101377002358605273261341901347656498326200625 : Int) * 841510165192716149519481 * 841510165192716149519481 := rfl
  have hBridge15 : (q11EdgeS000G002082P08LogP1 * (q11EdgeS000G002082P08LogY ^ 2)) = N3.frac (1101377002358605273261341901347656498326200625) (708139358122672422597745768334344956867198509361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708139358122672422597745768334344956867198509361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708139358122672422597745768334344956867198509361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1101377002358605273261341901347656498326200625 : Int) * 708139358122672422597745768334344956867198509361 = (1101377002358605273261341901347656498326200625 : Int) * 708139358122672422597745768334344956867198509361 := rfl
  have hBridge19 : (q11EdgeS000G002082P08LogP1 * (q11EdgeS000G002082P08LogY ^ 2)) = q11EdgeS000G002082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 1 q11EdgeS000G002082P08LogP1 q11EdgeS000G002082P08LogP2 q11EdgeS000G002082P08LogP1_exact hBridge19
theorem q11EdgeS000G002082P08LogP3_exact : (q11EdgeS000G002082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P08LogP3 := by
  have hBridge1 : q11EdgeS000G002082P08LogP3 = N3.frac (36551399130811062379747876946111942312014237775647227415681624515625) (595906468233274051001777010907548533138174774705240608245921519630361641) := rfl
  have hBridge2 : q11EdgeS000G002082P08LogP2 = N3.frac (1101377002358605273261341901347656498326200625) (708139358122672422597745768334344956867198509361) := rfl
  have hBridge3 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt4 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge8 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge10 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge9.trans hBridge8
  have hInt11 : (708139358122672422597745768334344956867198509361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595906468233274051001777010907548533138174774705240608245921519630361641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1101377002358605273261341901347656498326200625 : Int) * (33187000502585425327225 : Int) * (595906468233274051001777010907548533138174774705240608245921519630361641 : Int) = (36551399130811062379747876946111942312014237775647227415681624515625 : Int) * 708139358122672422597745768334344956867198509361 * 841510165192716149519481 := rfl
  have hBridge15 : (q11EdgeS000G002082P08LogP2 * (q11EdgeS000G002082P08LogY ^ 2)) = N3.frac (36551399130811062379747876946111942312014237775647227415681624515625) (595906468233274051001777010907548533138174774705240608245921519630361641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595906468233274051001777010907548533138174774705240608245921519630361641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595906468233274051001777010907548533138174774705240608245921519630361641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36551399130811062379747876946111942312014237775647227415681624515625 : Int) * 595906468233274051001777010907548533138174774705240608245921519630361641 = (36551399130811062379747876946111942312014237775647227415681624515625 : Int) * 595906468233274051001777010907548533138174774705240608245921519630361641 := rfl
  have hBridge19 : (q11EdgeS000G002082P08LogP2 * (q11EdgeS000G002082P08LogY ^ 2)) = q11EdgeS000G002082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 2 q11EdgeS000G002082P08LogP2 q11EdgeS000G002082P08LogP3 q11EdgeS000G002082P08LogP2_exact hBridge19
theorem q11EdgeS000G002082P08LogP4_exact : (q11EdgeS000G002082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P08LogP4 := by
  have hBridge1 : q11EdgeS000G002082P08LogP4 = N3.frac (1213031301324427205660532753617365044531188167211043157817801469718211787972229347750390625) (501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321) := rfl
  have hBridge2 : q11EdgeS000G002082P08LogP3 = N3.frac (36551399130811062379747876946111942312014237775647227415681624515625) (595906468233274051001777010907548533138174774705240608245921519630361641) := rfl
  have hBridge3 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt4 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge8 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge10 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge9.trans hBridge8
  have hInt11 : (595906468233274051001777010907548533138174774705240608245921519630361641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36551399130811062379747876946111942312014237775647227415681624515625 : Int) * (33187000502585425327225 : Int) * (501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321 : Int) = (1213031301324427205660532753617365044531188167211043157817801469718211787972229347750390625 : Int) * 595906468233274051001777010907548533138174774705240608245921519630361641 * 841510165192716149519481 := rfl
  have hBridge15 : (q11EdgeS000G002082P08LogP3 * (q11EdgeS000G002082P08LogY ^ 2)) = N3.frac (1213031301324427205660532753617365044531188167211043157817801469718211787972229347750390625) (501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1213031301324427205660532753617365044531188167211043157817801469718211787972229347750390625 : Int) * 501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321 = (1213031301324427205660532753617365044531188167211043157817801469718211787972229347750390625 : Int) * 501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321 := rfl
  have hBridge19 : (q11EdgeS000G002082P08LogP3 * (q11EdgeS000G002082P08LogY ^ 2)) = q11EdgeS000G002082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 3 q11EdgeS000G002082P08LogP3 q11EdgeS000G002082P08LogP4 q11EdgeS000G002082P08LogP3_exact hBridge19
theorem q11EdgeS000G002082P08LogP5_exact : (q11EdgeS000G002082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P08LogP5 := by
  have hBridge1 : q11EdgeS000G002082P08LogP5 = N3.frac (40256870406705618185630578108646445808328070293526296747950615556373716148316562990366840927690614499262197265625) (421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401) := rfl
  have hBridge2 : q11EdgeS000G002082P08LogP4 = N3.frac (1213031301324427205660532753617365044531188167211043157817801469718211787972229347750390625) (501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321) := rfl
  have hBridge3 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt4 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge8 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge10 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge9.trans hBridge8
  have hInt11 : (501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213031301324427205660532753617365044531188167211043157817801469718211787972229347750390625 : Int) * (33187000502585425327225 : Int) * (421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401 : Int) = (40256870406705618185630578108646445808328070293526296747950615556373716148316562990366840927690614499262197265625 : Int) * 501461350522390505180393284536999460853901294201296997623014528839421100159171520869940404628321 * 841510165192716149519481 := rfl
  have hBridge15 : (q11EdgeS000G002082P08LogP4 * (q11EdgeS000G002082P08LogY ^ 2)) = N3.frac (40256870406705618185630578108646445808328070293526296747950615556373716148316562990366840927690614499262197265625) (421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40256870406705618185630578108646445808328070293526296747950615556373716148316562990366840927690614499262197265625 : Int) * 421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401 = (40256870406705618185630578108646445808328070293526296747950615556373716148316562990366840927690614499262197265625 : Int) * 421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401 := rfl
  have hBridge19 : (q11EdgeS000G002082P08LogP4 * (q11EdgeS000G002082P08LogY ^ 2)) = q11EdgeS000G002082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 4 q11EdgeS000G002082P08LogP4 q11EdgeS000G002082P08LogP5 q11EdgeS000G002082P08LogP4_exact hBridge19
theorem q11EdgeS000G002082P08LogP6_exact : (q11EdgeS000G002082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P08LogP6 := by
  have hBridge1 : q11EdgeS000G002082P08LogP6 = N3.frac (1336004778419855686423642380238768499563719731751122187706178480013394969574017540626736461552945401460585819840711803699051015869140625) (355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881) := rfl
  have hBridge2 : q11EdgeS000G002082P08LogP5 = N3.frac (40256870406705618185630578108646445808328070293526296747950615556373716148316562990366840927690614499262197265625) (421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401) := rfl
  have hBridge3 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hInt4 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge8 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge10 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge9.trans hBridge8
  have hInt11 : (421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40256870406705618185630578108646445808328070293526296747950615556373716148316562990366840927690614499262197265625 : Int) * (33187000502585425327225 : Int) * (355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881 : Int) = (1336004778419855686423642380238768499563719731751122187706178480013394969574017540626736461552945401460585819840711803699051015869140625 : Int) * 421984823915859370814299987898874251031125186932452105652183050361211987890609837058614628503259793855474310792553821401 * 841510165192716149519481 := rfl
  have hBridge15 : (q11EdgeS000G002082P08LogP5 * (q11EdgeS000G002082P08LogY ^ 2)) = N3.frac (1336004778419855686423642380238768499563719731751122187706178480013394969574017540626736461552945401460585819840711803699051015869140625) (355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1336004778419855686423642380238768499563719731751122187706178480013394969574017540626736461552945401460585819840711803699051015869140625 : Int) * 355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881 = (1336004778419855686423642380238768499563719731751122187706178480013394969574017540626736461552945401460585819840711803699051015869140625 : Int) * 355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881 := rfl
  have hBridge19 : (q11EdgeS000G002082P08LogP5 * (q11EdgeS000G002082P08LogY ^ 2)) = q11EdgeS000G002082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08LogY ^ 2) 5 q11EdgeS000G002082P08LogP5 q11EdgeS000G002082P08LogP6 q11EdgeS000G002082P08LogP5_exact hBridge19
def q11EdgeS000G002082P08LogPositive : QI := ⟨((79885463185 : Rat) / 274877906944), ((319541856163 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P08LogPositive_exact : logPos q11EdgeS000G002082P08LogArgument q11EdgeS000G002082P08LogK = q11EdgeS000G002082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P08LogArgument q11EdgeS000G002082P08LogK q11EdgeS000G002082P08LogDown q11EdgeS000G002082P08LogUp q11EdgeS000G002082P08LogY q11EdgeS000G002082P08LogH0 q11EdgeS000G002082P08LogP6 q11EdgeS000G002082P08LogPositive
    q11EdgeS000G002082P08LogDown_exact q11EdgeS000G002082P08LogUp_exact q11EdgeS000G002082P08LogY_exact q11EdgeS000G002082P08LogH0_exact q11EdgeS000G002082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P08LogDown = N3.frac (367582817803) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P08LogUp = N3.frac (735165635607) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P08LogY = N3.frac (-182172996085) (917338631691) := rfl
  have hBridge7 : q11EdgeS000G002082P08LogH0 = N3.frac (10976792361642636515091721993423418334164852179731279771149164561655392865134578200182328258356338584932887046236791012884) (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959) := rfl
  have hBridge8 : q11EdgeS000G002082P08LogP6 = N3.frac (1336004778419855686423642380238768499563719731751122187706178480013394969574017540626736461552945401460585819840711803699051015869140625) (355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367582817803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367582817802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917338631691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917338631690 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182172996085 : Int) * 1 < (0 : Int) * 917338631691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182172996084 rfl
  have hBridge16 : q11EdgeS000G002082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082P08LogY) = N3.frac (182172996085) (917338631691) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182172996085) (917338631691))
  have hInt18 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182172996085 : Int) * (10976792361642636515091721993423418334164852179731279771149164561655392865134578200182328258356338584932887046236791012884 : Int) * (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 : Int) = (-1999675151923381926032882314123832783937130837882790146101596451641468625539298447459941632095734137567913271861842143173080116559140 : Int) * 917338631691 * 10830943813840390517567033022737772443132213131266270711739364959271107689192319151171108798250334708957173977008881415959 := rfl
  have hBridge22 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0) = N3.frac (-1999675151923381926032882314123832783937130837882790146101596451641468625539298447459941632095734137567913271861842143173080116559140) (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1999675151923381926032882314123832783937130837882790146101596451641468625539298447459941632095734137567913271861842143173080116559140 : Int) * (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 : Int) = (-3999350303846763852065764628247665567874261675765580292203192903282937251078596894919883264191468275135826543723684286346160233118280 : Int) * 1 * 9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) = N3.frac (-3999350303846763852065764628247665567874261675765580292203192903282937251078596894919883264191468275135826543723684286346160233118280) (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325751093458737808171490971723637392607697643125177723524141630476742001611365914898694238659243918950670963806816369359417747371829059060524731232057011771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182172996085 : Int) * (1336004778419855686423642380238768499563719731751122187706178480013394969574017540626736461552945401460585819840711803699051015869140625 : Int) * (325751093458737808171490971723637392607697643125177723524141630476742001611365914898694238659243918950670963806816369359417747371829059060524731232057011771 : Int) = (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125 : Int) * 917338631691 * 355104518882254055671458383457809103908054595298856435244393227480753812734792622397423636444047439410446220676166019734741801945461156444212881 := rfl
  have hBridge32 : ((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) = N3.frac (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125) (325751093458737808171490971723637392607697643125177723524141630476742001611365914898694238659243918950670963806816369359417747371829059060524731232057011771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917338631691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182172996085 : Int) * (-182172996085 : Int) * (841510165192716149519481 : Int) = (33187000502585425327225 : Int) * 917338631691 * 917338631691 := rfl
  have hBridge37 : (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) = N3.frac (33187000502585425327225) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082P08LogY ^ 2) = (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogY) := pow_two q11EdgeS000G002082P08LogY
  have hBridge39 : (q11EdgeS000G002082P08LogY ^ 2) = N3.frac (33187000502585425327225) (841510165192716149519481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841510165192716149519481 - (33187000502585425327225 : Int) * 1) * (841510165192716149519481 : Int) = (808323164690130724192256 : Int) * 1 * 841510165192716149519481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2)) = N3.frac (808323164690130724192256) (841510165192716149519481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325751093458737808171490971723637392607697643125177723524141630476742001611365914898694238659243918950670963806816369359417747371829059060524731232057011771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841510165192716149519481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312904306634888686626814410399031013697723963393737633817702019605050006123743959475307783879357127929780525996606111475555077095690938107642981747099959296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808323164690130724192256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125 : Int) * 841510165192716149519481 * (312904306634888686626814410399031013697723963393737633817702019605050006123743959475307783879357127929780525996606111475555077095690938107642981747099959296 : Int) = (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125 : Int) * 325751093458737808171490971723637392607697643125177723524141630476742001611365914898694238659243918950670963806816369359417747371829059060524731232057011771 * (808323164690130724192256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))) = N3.frac (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125) (312904306634888686626814410399031013697723963393737633817702019605050006123743959475307783879357127929780525996606111475555077095690938107642981747099959296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312904306634888686626814410399031013697723963393737633817702019605050006123743959475307783879357127929780525996606111475555077095690938107642981747099959296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125 : Int) * (156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648 : Int) = (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125 : Int) * 1 * 312904306634888686626814410399031013697723963393737633817702019605050006123743959475307783879357127929780525996606111475555077095690938107642981747099959296 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2)))) = N3.frac (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125) (156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G002082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G002082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G002082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735165635607 : Int) * 549755813888 - (367582817803 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G002082P08LogUp - q11EdgeS000G002082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735165635606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367582817803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735165635606 : Int) = (1 : Int) * 1099511627776 * (367582817803 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082P08LogUp - q11EdgeS000G002082P08LogDown) / q11EdgeS000G002082P08LogDown) = N3.frac (1) (735165635606) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3999350303846763852065764628247665567874261675765580292203192903282937251078596894919883264191468275135826543723684286346160233118280 : Int) * 156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648 - (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125 : Int) * 9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669) * (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) = (-4849151260205345556016237530608140621604480482121840385478526280979757583650111402855829459207025651532091914959590525261986417931977008318527655903499950145 : Int) * 9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 * 156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) = N3.frac (-4849151260205345556016237530608140621604480482121840385478526280979757583650111402855829459207025651532091914959590525261986417931977008318527655903499950145) (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4849151260205345556016237530608140621604480482121840385478526280979757583650111402855829459207025651532091914959590525261986417931977008318527655903499950145 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896) * (5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 : Int) = (1669437956839850036382462456572528364516022152031798989770318567238949709566772851121919369582690170960801807246050852744831165926050358675709898081024574924370706735340491 : Int) * 12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) + ((q11EdgeS000G002082P08LogK : Rat) * L2.lo)) = N3.frac (1669437956839850036382462456572528364516022152031798989770318567238949709566772851121919369582690170960801807246050852744831165926050358675709898081024574924370706735340491) (5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3999350303846763852065764628247665567874261675765580292203192903282937251078596894919883264191468275135826543723684286346160233118280 : Int) * 156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648 + (243383993268621662449119190986677255236242838900334432495354287369791452539766191546315789856811475640498053839648506738880509232144227950439453125 : Int) * 9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669) * (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) = (-4849151222724210592648501513443785209656183175740443194827023676695197328702227711731835961074394013583124666322890233956116380144378586568316551535824168895 : Int) * 9935643178110444865254033371448879863684230504040383344887377742359029872313590959082279525198253416797538697587559971070307670556669 * 156452153317444343313407205199515506848861981696868816908851009802525003061871979737653891939678563964890262998303055737777538547845469053821490873549979648 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) = N3.frac (-4849151222724210592648501513443785209656183175740443194827023676695197328702227711731835961074394013583124666322890233956116380144378586568316551535824168895) (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735165635606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4849151222724210592648501513443785209656183175740443194827023676695197328702227711731835961074394013583124666322890233956116380144378586568316551535824168895 : Int) * 735165635606 + (1 : Int) * 12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896) * (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) = (-4849151222707824059842852925755230764832196401026706218922084524440633088238881658410156372328571422325323614287767410624494106542259286384624198715460511679 : Int) * 12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 * 735165635606 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) + ((q11EdgeS000G002082P08LogUp - q11EdgeS000G002082P08LogDown) / q11EdgeS000G002082P08LogDown)) = N3.frac (-4849151222707824059842852925755230764832196401026706218922084524440633088238881658410156372328571422325323614287767410624494106542259286384624198715460511679) (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4849151222707824059842852925755230764832196401026706218922084524440633088238881658410156372328571422325323614287767410624494106542259286384624198715460511679 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896) * (5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 : Int) = (1669437974720061626284115470115825689272366201435703361310294748807945850196165127981425743996284594086339512834953499793203845465057096015546174925155825107068124374721589 : Int) * 12046815805443214435132354800362694027362372590658898901981527754794425235764142439799349679355249425296550250869335291808870468184101117144254797263348432896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) + ((q11EdgeS000G002082P08LogUp - q11EdgeS000G002082P08LogDown) / q11EdgeS000G002082P08LogDown)) + ((q11EdgeS000G002082P08LogK : Rat) * L2.hi)) = N3.frac (1669437974720061626284115470115825689272366201435703361310294748807945850196165127981425743996284594086339512834953499793203845465057096015546174925155825107068124374721589) (5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319541852740 : Int) * 5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 ≤ (1669437956839850036382462456572528364516022152031798989770318567238949709566772851121919369582690170960801807246050852744831165926050358675709898081024574924370706735340491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3013904644729848398072597088327653701708800666257144804817442693666031048919378789988819136797629644270936080185524264190843377139402262925875773069787855025750085013078016 rfl
  have hInt115 : (1669437956839850036382462456572528364516022152031798989770318567238949709566772851121919369582690170960801807246050852744831165926050358675709898081024574924370706735340491 : Int) * 1099511627776 < ((319541852740 : Int)+1) * 5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2730464769334184364041143260661210256345919540317723827490338408893261379938492475326880287638581667687639288156558375412232827248310748407711299905060144974249914986921983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) + ((q11EdgeS000G002082P08LogK : Rat) * L2.lo))) = N3.frac (319541852740) 1099511627776 := root129_rdn_cert (319541852740 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319541856163 : Int)-1) * 5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 < (1669437974720061626284115470115825689272366201435703361310294748807945850196165127981425743996284594086339512834953499793203845465057096015546174925155825107068124374721589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5282319909677205118979737845629137581234511808818184300786385973452250976722619871004710349918180389344627751330178234284179021139742321617039174107466914173356508199256063 rfl
  have hInt119 : (1669437974720061626284115470115825689272366201435703361310294748807945850196165127981425743996284594086339512834953499793203845465057096015546174925155825107068124374721589 : Int) * 1099511627776 ≤ (319541856163 : Int) * 5744369414064032762113740348988863958054720206574868632307781102559292428857871265315699424436211311958575368342082639603076204387713011333587072974848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462049504386827643134002503359726376820208397756684331521395129107041452135251394310989074518030922613947617011904405318897183247970689716547898867381085826643491800743936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) + ((q11EdgeS000G002082P08LogUp - q11EdgeS000G002082P08LogDown) / q11EdgeS000G002082P08LogDown)) + ((q11EdgeS000G002082P08LogK : Rat) * L2.hi))) = N3.frac (319541856163) 1099511627776 := root129_rup_cert (319541856163 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082P08LogPositive.lo = N3.frac (79885463185) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G002082P08LogPositive.hi = N3.frac (319541856163) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319541852740 : Int) * 274877906944 = (79885463185 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) + ((q11EdgeS000G002082P08LogK : Rat) * L2.lo))) = q11EdgeS000G002082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319541856163 : Int) * 1099511627776 = (319541856163 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082P08LogY * q11EdgeS000G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082P08LogY) * q11EdgeS000G002082P08LogP6) / ((1 : Rat) - (q11EdgeS000G002082P08LogY ^ 2))))) + ((q11EdgeS000G002082P08LogUp - q11EdgeS000G002082P08LogDown) / q11EdgeS000G002082P08LogDown)) + ((q11EdgeS000G002082P08LogK : Rat) * L2.hi))) = q11EdgeS000G002082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082P08LogValue : QI := ⟨((79885463185 : Rat) / 274877906944), ((319541856163 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P08LogValue_exact : logI q11EdgeS000G002082P08LogArgument = q11EdgeS000G002082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P08LogArgument q11EdgeS000G002082P08LogK q11EdgeS000G002082P08LogPositive q11EdgeS000G002082P08LogValue q11EdgeS000G002082P08LogK_exact q11EdgeS000G002082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P08LogArgument = N3.frac (2089481772643283005242961128841872547728641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (2089481772643283005242961128841872547728641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089481772643283005242961128841872547728640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P08LogPositive.lo = N3.frac (79885463185) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G002082P08LogPositive.hi = N3.frac (319541856163) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082P08LogValue.lo = N3.frac (79885463185) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G002082P08LogValue.hi = N3.frac (319541856163) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79885463185 : Int) * 274877906944 = (79885463185 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G002082P08LogPositive.lo = q11EdgeS000G002082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319541856163 : Int) * 1099511627776 = (319541856163 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082P08LogPositive.hi = q11EdgeS000G002082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P08AtanMagnitude : Rat := ((1445493564817528682879 : Rat) / 5488780775000000000)
def q11EdgeS000G002082P08AtanReduced : Rat := ((5488780775000000000 : Rat) / 1445493564817528682879)
def q11EdgeS000G002082P08AtanRatio : Rat := ((5488780775000000000 : Rat) / 1445493564817528682879)
def q11EdgeS000G002082P08AtanDown : Rat := ((2087514753 : Rat) / 549755813888)
def q11EdgeS000G002082P08AtanUp : Rat := ((4175029507 : Rat) / 1099511627776)
def q11EdgeS000G002082P08AtanIndex : Nat := 0
theorem q11EdgeS000G002082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P08AtanArgument = q11EdgeS000G002082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P08AtanArgument = N3.frac (1445493564817528682879) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (1445493564817528682879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445493564817528682879 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P08AtanMagnitude = N3.frac (1445493564817528682879) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1445493564817528682879 : Int) * 5488780775000000000 = (1445493564817528682879 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082P08AtanArgument = q11EdgeS000G002082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P08AtanMagnitude = q11EdgeS000G002082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P08AtanMagnitude = N3.frac (1445493564817528682879) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (1445493564817528682879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1440004784042528682878 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (1445493564817528682879 : Int) = (5488780775000000000 : Int) * 1 * (1445493564817528682879 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P08AtanMagnitude) = N3.frac (5488780775000000000) (1445493564817528682879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P08AtanReduced = N3.frac (5488780775000000000) (1445493564817528682879) := rfl
  have hInt14 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 1445493564817528682879 = (5488780775000000000 : Int) * 1445493564817528682879 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P08AtanMagnitude) = q11EdgeS000G002082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P08AtanIndex_exact : atIdx q11EdgeS000G002082P08AtanReduced = q11EdgeS000G002082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P08AtanReduced = N3.frac (5488780775000000000) (1445493564817528682879) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1445493564817528682879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1445493564817528682878 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 1445493564817528682879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1401583318617528682878 rfl
  have hBridge13 : q11EdgeS000G002082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P08AtanIndex]
theorem q11EdgeS000G002082P08AtanRatio_exact : (q11EdgeS000G002082P08AtanReduced - (q11EdgeS000G002082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P08AtanReduced * ((q11EdgeS000G002082P08AtanIndex : Rat) / 4)) = q11EdgeS000G002082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P08AtanReduced = N3.frac (5488780775000000000) (1445493564817528682879) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 1445493564817528682879) * (1445493564817528682879 : Int) = (5488780775000000000 : Int) * 1445493564817528682879 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P08AtanReduced - ((q11EdgeS000G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (1445493564817528682879) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1445493564817528682879 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P08AtanReduced * ((q11EdgeS000G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P08AtanReduced * ((q11EdgeS000G002082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (1445493564817528682879 : Int) = (5488780775000000000 : Int) * 1445493564817528682879 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P08AtanReduced - ((q11EdgeS000G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P08AtanReduced * ((q11EdgeS000G002082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (1445493564817528682879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P08AtanRatio = N3.frac (5488780775000000000) (1445493564817528682879) := rfl
  have hInt35 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1445493564817528682879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 1445493564817528682879 = (5488780775000000000 : Int) * 1445493564817528682879 := rfl
  have hBridge38 : ((q11EdgeS000G002082P08AtanReduced - ((q11EdgeS000G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P08AtanReduced * ((q11EdgeS000G002082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P08AtanDown_exact : rdn q11EdgeS000G002082P08AtanRatio = q11EdgeS000G002082P08AtanDown := by
  have hBridge1 : q11EdgeS000G002082P08AtanRatio = N3.frac (5488780775000000000) (1445493564817528682879) := rfl
  have hInt2 : 0 < (1445493564817528682879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4175029506 : Int) * 1445493564817528682879 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579559049378857972226 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((4175029506 : Int)+1) * 1445493564817528682879 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 865934515438670710652 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P08AtanRatio) = N3.frac (4175029506) 1099511627776 := root129_rdn_cert (4175029506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4175029506 : Int) * 549755813888 = (2087514753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P08AtanRatio) = q11EdgeS000G002082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P08AtanUp_exact : rup q11EdgeS000G002082P08AtanRatio = q11EdgeS000G002082P08AtanUp := by
  have hBridge1 : q11EdgeS000G002082P08AtanRatio = N3.frac (5488780775000000000) (1445493564817528682879) := rfl
  have hInt2 : 0 < (1445493564817528682879 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4175029507 : Int)-1) * 1445493564817528682879 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579559049378857972225 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (4175029507 : Int) * 1445493564817528682879 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 865934515438670710653 rfl
  have hBridge5 : (rup q11EdgeS000G002082P08AtanRatio) = N3.frac (4175029507) 1099511627776 := root129_rup_cert (4175029507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P08AtanUp = N3.frac (4175029507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4175029507 : Int) * 1099511627776 = (4175029507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P08AtanRatio) = q11EdgeS000G002082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P08AtanH0 : Rat := ((970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G002082P08AtanH1 : Rat := ((3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G002082P08AtanH2 : Rat := ((2125715982266565832735269219684203204628034243251690217919107682006979293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G002082P08AtanH3 : Rat := ((1004771107794133488406143475173111904261186323975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G002082P08AtanH4 : Rat := ((3324506784479634296582903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G002082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P08AtanP1 : Rat := ((4357717843992651009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G002082P08AtanP2 : Rat := ((18989704807851958677567863199668718081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G002082P08AtanP3 : Rat := ((82751775493329516469862559212493489541635540751841193729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G002082P08AtanP4 : Rat := ((360608888689355794839277463331218095390522995136687472052858786109856322561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G002082P08AtanP5 : Rat := ((1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G002082P08AtanP6 : Rat := ((6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G002082P08AtanH6_exact : hsum (-q11EdgeS000G002082P08AtanDown ^ 2) 6 0 = q11EdgeS000G002082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge8 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (-4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P08AtanH5_exact : hsum (-q11EdgeS000G002082P08AtanDown ^ 2) 5 1 = q11EdgeS000G002082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge8 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (-4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4357717843992651009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH6)) = q11EdgeS000G002082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P08AtanDown ^ 2) 5 0 q11EdgeS000G002082P08AtanH6 q11EdgeS000G002082P08AtanH5 q11EdgeS000G002082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce06e48b7ad3afbe : q11EdgeS000G002082P08AtanH4 = N3.frac (3324506784479634296582903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanH4_exact : hsum (-q11EdgeS000G002082P08AtanDown ^ 2) 4 2 = q11EdgeS000G002082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge8 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (-4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P08AtanH4 = N3.frac (3324506784479634296582903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce06e48b7ad3afbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4357717843992651009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4357717843992651009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH5) = N3.frac (-4357717843992651009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4357717843992651009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324506784479634296582903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH5)) = N3.frac (3324506784479634296582903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324506784479634296582903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324506784479634296582903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH5)) = q11EdgeS000G002082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P08AtanDown ^ 2) 4 1 q11EdgeS000G002082P08AtanH5 q11EdgeS000G002082P08AtanH4 q11EdgeS000G002082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4e94a2c43b61eb5d : q11EdgeS000G002082P08AtanH3 = N3.frac (1004771107794133488406143475173111904261186323975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanH3_exact : hsum (-q11EdgeS000G002082P08AtanDown ^ 2) 3 3 = q11EdgeS000G002082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge8 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (-4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P08AtanH3 = N3.frac (1004771107794133488406143475173111904261186323975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e94a2c43b61eb5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P08AtanH4 = N3.frac (3324506784479634296582903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce06e48b7ad3afbe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4357717843992651009 : Int) * (3324506784479634296582903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1609695837466836984263902761810250323899903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH4) = N3.frac (-1609695837466836984263902761810250323899903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1609695837466836984263902761810250323899903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004771107794133488406143475173111904261186323975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH4)) = N3.frac (1004771107794133488406143475173111904261186323975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004771107794133488406143475173111904261186323975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004771107794133488406143475173111904261186323975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH4)) = q11EdgeS000G002082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P08AtanDown ^ 2) 3 2 q11EdgeS000G002082P08AtanH4 q11EdgeS000G002082P08AtanH3 q11EdgeS000G002082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1ff40c00b542b92 : q11EdgeS000G002082P08AtanH2 = N3.frac (2125715982266565832735269219684203204628034243251690217919107682006979293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanH2_exact : hsum (-q11EdgeS000G002082P08AtanDown ^ 2) 2 4 = q11EdgeS000G002082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge8 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (-4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P08AtanH2 = N3.frac (2125715982266565832735269219684203204628034243251690217919107682006979293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1ff40c00b542b92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P08AtanH3 = N3.frac (1004771107794133488406143475173111904261186323975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e94a2c43b61eb5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4357717843992651009 : Int) * (1004771107794133488406143475173111904261186323975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4378508985562758927117179424126945381464035357768214189955784640775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH3) = N3.frac (-4378508985562758927117179424126945381464035357768214189955784640775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4378508985562758927117179424126945381464035357768214189955784640775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125715982266565832735269219684203204628034243251690217919107682006979293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH3)) = N3.frac (2125715982266565832735269219684203204628034243251690217919107682006979293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125715982266565832735269219684203204628034243251690217919107682006979293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125715982266565832735269219684203204628034243251690217919107682006979293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH3)) = q11EdgeS000G002082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P08AtanDown ^ 2) 2 3 q11EdgeS000G002082P08AtanH3 q11EdgeS000G002082P08AtanH2 q11EdgeS000G002082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4a4a680d497ddeeb : q11EdgeS000G002082P08AtanH1 = N3.frac (3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanH1_exact : hsum (-q11EdgeS000G002082P08AtanDown ^ 2) 1 5 = q11EdgeS000G002082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge8 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (-4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P08AtanH1 = N3.frac (3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4a4a680d497ddeeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P08AtanH2 = N3.frac (2125715982266565832735269219684203204628034243251690217919107682006979293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a1ff40c00b542b92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4357717843992651009 : Int) * (2125715982266565832735269219684203204628034243251690217919107682006979293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-9263270467183379626288968854856129350851531972267944463784995612293015836561504139238556637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH2) = N3.frac (-9263270467183379626288968854856129350851531972267944463784995612293015836561504139238556637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-9263270467183379626288968854856129350851531972267944463784995612293015836561504139238556637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH2)) = N3.frac (3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH2)) = q11EdgeS000G002082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P08AtanDown ^ 2) 1 4 q11EdgeS000G002082P08AtanH2 q11EdgeS000G002082P08AtanH1 q11EdgeS000G002082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c546fdad4c22ebc2 : q11EdgeS000G002082P08AtanH0 = N3.frac (970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanH0_exact : hsum (-q11EdgeS000G002082P08AtanDown ^ 2) 0 6 = q11EdgeS000G002082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge8 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (-4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P08AtanH0 = N3.frac (970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c546fdad4c22ebc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P08AtanH1 = N3.frac (3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4a4a680d497ddeeb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4357717843992651009 : Int) * (3212296463429029628463009245887488416463671043479518025969776688027048255427281767670552610387049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4666093872959722900586291305620861296662032914843866593320886563817833227390738339336042876253116063901198356794147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH1) = N3.frac (-4666093872959722900586291305620861296662032914843866593320886563817833227390738339336042876253116063901198356794147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4666093872959722900586291305620861296662032914843866593320886563817833227390738339336042876253116063901198356794147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH1)) = N3.frac (970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P08AtanDown ^ 2)) * q11EdgeS000G002082P08AtanH1)) = q11EdgeS000G002082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P08AtanDown ^ 2) 0 5 q11EdgeS000G002082P08AtanH1 q11EdgeS000G002082P08AtanH0 q11EdgeS000G002082P08AtanH1_exact hBridge33
theorem q11EdgeS000G002082P08AtanP0_exact : (q11EdgeS000G002082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a2dad846b461116 : q11EdgeS000G002082P08AtanP1 = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanP1_exact : (q11EdgeS000G002082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P08AtanP1 = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3a2dad846b461116
  have hBridge2 : q11EdgeS000G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge10 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4357717843992651009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P08AtanP0 * (q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4357717843992651009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4357717843992651009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P08AtanP0 * (q11EdgeS000G002082P08AtanDown ^ 2)) = q11EdgeS000G002082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08AtanDown ^ 2) 0 q11EdgeS000G002082P08AtanP0 q11EdgeS000G002082P08AtanP1 q11EdgeS000G002082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_80b7fe7feb622729 : q11EdgeS000G002082P08AtanP2 = N3.frac (18989704807851958677567863199668718081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanP2_exact : (q11EdgeS000G002082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P08AtanP2 = N3.frac (18989704807851958677567863199668718081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80b7fe7feb622729
  have hBridge2 : q11EdgeS000G002082P08AtanP1 = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3a2dad846b461116
  have hBridge3 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge10 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4357717843992651009 : Int) * (4357717843992651009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18989704807851958677567863199668718081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P08AtanP1 * (q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (18989704807851958677567863199668718081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18989704807851958677567863199668718081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18989704807851958677567863199668718081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P08AtanP1 * (q11EdgeS000G002082P08AtanDown ^ 2)) = q11EdgeS000G002082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08AtanDown ^ 2) 1 q11EdgeS000G002082P08AtanP1 q11EdgeS000G002082P08AtanP2 q11EdgeS000G002082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51c2557a7357873c : q11EdgeS000G002082P08AtanP3 = N3.frac (82751775493329516469862559212493489541635540751841193729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanP3_exact : (q11EdgeS000G002082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P08AtanP3 = N3.frac (82751775493329516469862559212493489541635540751841193729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_51c2557a7357873c
  have hBridge2 : q11EdgeS000G002082P08AtanP2 = N3.frac (18989704807851958677567863199668718081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80b7fe7feb622729
  have hBridge3 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge10 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18989704807851958677567863199668718081 : Int) * (4357717843992651009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (82751775493329516469862559212493489541635540751841193729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P08AtanP2 * (q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (82751775493329516469862559212493489541635540751841193729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82751775493329516469862559212493489541635540751841193729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (82751775493329516469862559212493489541635540751841193729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P08AtanP2 * (q11EdgeS000G002082P08AtanDown ^ 2)) = q11EdgeS000G002082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08AtanDown ^ 2) 2 q11EdgeS000G002082P08AtanP2 q11EdgeS000G002082P08AtanP3 q11EdgeS000G002082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26024fbe3ae26e70 : q11EdgeS000G002082P08AtanP4 = N3.frac (360608888689355794839277463331218095390522995136687472052858786109856322561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanP4_exact : (q11EdgeS000G002082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P08AtanP4 = N3.frac (360608888689355794839277463331218095390522995136687472052858786109856322561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26024fbe3ae26e70
  have hBridge2 : q11EdgeS000G002082P08AtanP3 = N3.frac (82751775493329516469862559212493489541635540751841193729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_51c2557a7357873c
  have hBridge3 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge10 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82751775493329516469862559212493489541635540751841193729 : Int) * (4357717843992651009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (360608888689355794839277463331218095390522995136687472052858786109856322561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P08AtanP3 * (q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (360608888689355794839277463331218095390522995136687472052858786109856322561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (360608888689355794839277463331218095390522995136687472052858786109856322561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (360608888689355794839277463331218095390522995136687472052858786109856322561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P08AtanP3 * (q11EdgeS000G002082P08AtanDown ^ 2)) = q11EdgeS000G002082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08AtanDown ^ 2) 3 q11EdgeS000G002082P08AtanP3 q11EdgeS000G002082P08AtanP4 q11EdgeS000G002082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_92fbf91e6f2db982 : q11EdgeS000G002082P08AtanP5 = N3.frac (1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanP5_exact : (q11EdgeS000G002082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P08AtanP5 = N3.frac (1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92fbf91e6f2db982
  have hBridge2 : q11EdgeS000G002082P08AtanP4 = N3.frac (360608888689355794839277463331218095390522995136687472052858786109856322561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26024fbe3ae26e70
  have hBridge3 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge10 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (360608888689355794839277463331218095390522995136687472052858786109856322561 : Int) * (4357717843992651009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P08AtanP4 * (q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P08AtanP4 * (q11EdgeS000G002082P08AtanDown ^ 2)) = q11EdgeS000G002082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08AtanDown ^ 2) 4 q11EdgeS000G002082P08AtanP4 q11EdgeS000G002082P08AtanP5 q11EdgeS000G002082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b8cc0a6d1d75bee : q11EdgeS000G002082P08AtanP6 = N3.frac (6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanP6_exact : (q11EdgeS000G002082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P08AtanP6 = N3.frac (6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b8cc0a6d1d75bee
  have hBridge2 : q11EdgeS000G002082P08AtanP5 = N3.frac (1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92fbf91e6f2db982
  have hBridge3 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2087514753 : Int) * (2087514753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4357717843992651009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P08AtanDown ^ 2) = (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanDown) := pow_two q11EdgeS000G002082P08AtanDown
  have hBridge10 : (q11EdgeS000G002082P08AtanDown ^ 2) = N3.frac (4357717843992651009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1571431788943965408558424436493433080014452252597406121039441483441171030356897219358206114049 : Int) * (4357717843992651009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P08AtanP5 * (q11EdgeS000G002082P08AtanDown ^ 2)) = N3.frac (6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P08AtanP5 * (q11EdgeS000G002082P08AtanDown ^ 2)) = q11EdgeS000G002082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P08AtanDown ^ 2) 5 q11EdgeS000G002082P08AtanP5 q11EdgeS000G002082P08AtanP6 q11EdgeS000G002082P08AtanP5_exact hBridge19
def q11EdgeS000G002082P08AtanSeries : QI := ⟨((7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Rat) / (5005 * 2 ^ 507)), ((7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G002082P08AtanShifted : QI := ⟨((7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Rat) / (5005 * 2 ^ 507)), ((7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G002082P08AtanPositive : QI := ⟨((62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G002082P08AtanValue : QI := ⟨((1722933816737 : Rat) / 1099511627776), ((1722933816739 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b8d9403dba1d9bb6 : q11EdgeS000G002082P08AtanSeries.lo = N3.frac (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55b6b80c0e2cb79e : q11EdgeS000G002082P08AtanSeries.hi = N3.frac (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanSeries_exact : atser q11EdgeS000G002082P08AtanRatio = q11EdgeS000G002082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P08AtanRatio q11EdgeS000G002082P08AtanDown q11EdgeS000G002082P08AtanUp q11EdgeS000G002082P08AtanH0 q11EdgeS000G002082P08AtanP6 q11EdgeS000G002082P08AtanSeries
    q11EdgeS000G002082P08AtanDown_exact q11EdgeS000G002082P08AtanUp_exact q11EdgeS000G002082P08AtanH0_exact q11EdgeS000G002082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P08AtanDown = N3.frac (2087514753) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P08AtanUp = N3.frac (4175029507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P08AtanH0 = N3.frac (970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c546fdad4c22ebc2
  have hBridge7 : q11EdgeS000G002082P08AtanP6 = N3.frac (6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b8cc0a6d1d75bee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2087514753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2087514753 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2087514753 : Int) * (970860766585287008067654961776233023295868113591353762031652628594050766616463878726908184477488068273411412482803152093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (2026686173355676062080459754821537520895917371064230791483126115161310623342828239534023693173201938902217561196419938789040328029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanH0) = N3.frac (2026686173355676062080459754821537520895917371064230791483126115161310623342828239534023693173201938902217561196419938789040328029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2087514753 : Int) * (6847856347298411538919733382141270937440888047765583512294129915978557757135280886339683446568237907847708925441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (14295001151410125780960377118046489812077993865132024267567553074903889749682489867033005364061083853845946859107864531073 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanP6) = N3.frac (14295001151410125780960377118046489812077993865132024267567553074903889749682489867033005364061083853845946859107864531073) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14295001151410125780960377118046489812077993865132024267567553074903889749682489867033005364061083853845946859107864531073 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (14295001151410125780960377118046489812077993865132024267567553074903889749682489867033005364061083853845946859107864531073 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanP6) / (13 : Rat)) = N3.frac (14295001151410125780960377118046489812077993865132024267567553074903889749682489867033005364061083853845946859107864531073) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2026686173355676062080459754821537520895917371064230791483126115161310623342828239534023693173201938902217561196419938789040328029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (14295001151410125780960377118046489812077993865132024267567553074903889749682489867033005364061083853845946859107864531073 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanH0) - ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanP6) / (13 : Rat))) = N3.frac (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2026686173355676062080459754821537520895917371064230791483126115161310623342828239534023693173201938902217561196419938789040328029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (14295001151410125780960377118046489812077993865132024267567553074903889749682489867033005364061083853845946859107864531073 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (7962868040483353113243828266798581224131642426550802527429785212461302673705888759140795589671848709298942670503972009903845357838879759212695175224136193 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanH0) + ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanP6) / (13 : Rat))) = N3.frac (7962868040483353113243828266798581224131642426550802527429785212461302673705888759140795589671848709298942670503972009903845357838879759212695175224136193) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4175029507 : Int) * 549755813888 - (2087514753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G002082P08AtanUp - q11EdgeS000G002082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((7962868040483353113243828266798581224131642426550802527429785212461302673705888759140795589671848709298942670503972009903845357838879759212695175224136193 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanH0) + ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P08AtanUp - q11EdgeS000G002082P08AtanDown)) = N3.frac (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P08AtanSeries.lo = N3.frac (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8d9403dba1d9bb6
  have hBridge52 : q11EdgeS000G002082P08AtanSeries.hi = N3.frac (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55b6b80c0e2cb79e
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanH0) - ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanP6) / (13 : Rat))) = q11EdgeS000G002082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanH0) + ((q11EdgeS000G002082P08AtanDown * q11EdgeS000G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P08AtanUp - q11EdgeS000G002082P08AtanDown)) = q11EdgeS000G002082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ed6b47d46f3f42c8 : q11EdgeS000G002082P08AtanShifted.lo = N3.frac (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_533a33cd7aa2279b : q11EdgeS000G002082P08AtanShifted.hi = N3.frac (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanShifted_exact : atanS q11EdgeS000G002082P08AtanReduced = q11EdgeS000G002082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P08AtanReduced q11EdgeS000G002082P08AtanRatio q11EdgeS000G002082P08AtanIndex q11EdgeS000G002082P08AtanSeries q11EdgeS000G002082P08AtanShifted
    q11EdgeS000G002082P08AtanIndex_exact q11EdgeS000G002082P08AtanRatio_exact q11EdgeS000G002082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P08AtanSeries.lo = N3.frac (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8d9403dba1d9bb6
  have hBridge5 : q11EdgeS000G002082P08AtanSeries.hi = N3.frac (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55b6b80c0e2cb79e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P08AtanSeries.lo) = N3.frac (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P08AtanSeries.hi) = N3.frac (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P08AtanShifted.lo = N3.frac (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed6b47d46f3f42c8
  have hBridge17 : q11EdgeS000G002082P08AtanShifted.hi = N3.frac (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_533a33cd7aa2279b
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P08AtanSeries.lo) = q11EdgeS000G002082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P08AtanSeries.hi) = q11EdgeS000G002082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dd0aa653d99984b8 : q11EdgeS000G002082P08AtanPositive.lo = N3.frac (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3d52c1f8a742345 : q11EdgeS000G002082P08AtanPositive.hi = N3.frac (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P08AtanPositive_exact : atanP q11EdgeS000G002082P08AtanMagnitude = q11EdgeS000G002082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P08AtanMagnitude q11EdgeS000G002082P08AtanReduced q11EdgeS000G002082P08AtanShifted q11EdgeS000G002082P08AtanPositive
    q11EdgeS000G002082P08AtanReduced_exact q11EdgeS000G002082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P08AtanMagnitude = N3.frac (1445493564817528682879) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (1445493564817528682879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1440004784042528682878 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P08AtanShifted.lo = N3.frac (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed6b47d46f3f42c8
  have hBridge24 : q11EdgeS000G002082P08AtanShifted.hi = N3.frac (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_533a33cd7aa2279b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (7962868042390622582766721469687362246484522963693348145598508431461556651113723909628213427648183187550014120168880919848015297730446790252104094652600833 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P08AtanShifted.hi) = N3.frac (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (7962868040483353113243828266787574073245056629699463037048889415306002618429737100454768573804172714191687153306356595773518323271418380131182119535209983 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P08AtanShifted.lo) = N3.frac (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P08AtanPositive.lo = N3.frac (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd0aa653d99984b8
  have hBridge46 : q11EdgeS000G002082P08AtanPositive.hi = N3.frac (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3d52c1f8a742345
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P08AtanShifted.hi) = q11EdgeS000G002082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P08AtanShifted.lo) = q11EdgeS000G002082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P08AtanValue_exact : atanI q11EdgeS000G002082P08AtanArgument = q11EdgeS000G002082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P08AtanArgument q11EdgeS000G002082P08AtanMagnitude q11EdgeS000G002082P08AtanPositive q11EdgeS000G002082P08AtanValue
    q11EdgeS000G002082P08AtanMagnitude_exact q11EdgeS000G002082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P08AtanArgument = N3.frac (1445493564817528682879) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (1445493564817528682879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445493564817528682879 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P08AtanPositive.lo = N3.frac (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd0aa653d99984b8
  have hBridge10 : q11EdgeS000G002082P08AtanPositive.hi = N3.frac (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3d52c1f8a742345
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1722933816737 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20121723839694834358076062096999280229373508020995977960001903895765883184737856544909772688529774598619845531692107723662986998877899142758496437909171749133473697234944 rfl
  have hInt13 : (62677365621032546291606689771950030357893442143672574066132386106401646820696501414304016308693402949894791094876887072598057340216918650751800306703257499285084824577219 : Int) * 1099511627776 < ((1722933816737 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19876615985793910904170066888894601012922130261341764401726302396522079830412036392567685348802135329456784971380251054171808823905685799213938329143628250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P08AtanPositive.lo) = N3.frac (1722933816737) 1099511627776 := root129_rdn_cert (1722933816737 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1722933816739 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20121724059588033007610589172260578395932498705883293322150580984714256742536365079312775835031316232307693446467299182127109504158523340006849764052743023354471207927807 rfl
  have hInt17 : (62677365621068924569957676595949677685531414318715147054889137487666156005845825177568843667520754787197197744020122479860100667568611400339386646487596849814343971068733 : Int) * 1099511627776 ≤ (1722933816739 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19876615765900712254635539813633302846363139576454449039577625307573706272613527858164682202300593695768937056605059595707686318625061601965585003000056976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G002082P08AtanPositive.hi) = N3.frac (1722933816739) 1099511627776 := root129_rup_cert (1722933816739 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P08AtanValue.lo = N3.frac (1722933816737) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082P08AtanValue.hi = N3.frac (1722933816739) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722933816737 : Int) * 1099511627776 = (1722933816737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P08AtanPositive.lo) = q11EdgeS000G002082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722933816739 : Int) * 1099511627776 = (1722933816739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P08AtanPositive.hi) = q11EdgeS000G002082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P08 : EV := ⟨⟨((-33723184271 : Rat) / 34359738368), ((-1079141894691 : Rat) / 1099511627776)⟩, ⟨((79885463185 : Rat) / 549755813888), ((319541856163 : Rat) / 2199023255552)⟩, ⟨((1722933816737 : Rat) / 1099511627776), ((1722933816739 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082P08AtU_exact : edge q11EdgeS000G002082P08U q11EdgeS000G002082Y = q11EdgeS000G002082P08 := by
  refine q11Edge082_exact q11EdgeS000G002082P08U q11EdgeS000G002082Y q11EdgeS000G002082P08LogArgument q11EdgeS000G002082P08AtanArgument q11EdgeS000G002082P08LogValue q11EdgeS000G002082P08AtanValue q11EdgeS000G002082P08
    q11EdgeS000G002082P08LogArgument_exact q11EdgeS000G002082P08AtanArgument_exact q11EdgeS000G002082P08LogValue_exact q11EdgeS000G002082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P08U = N3.frac (1445493564817528682879) (1250004595902350605000) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (1445493564817528682879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445493564817528682879 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P08LogValue.lo = N3.frac (79885463185) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G002082P08LogValue.hi = N3.frac (319541856163) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79885463185 : Int) * (549755813888 : Int) = (79885463185 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.lo) = N3.frac (79885463185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319541856163 : Int) * (2199023255552 : Int) = (319541856163 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.hi) = N3.frac (319541856163) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P08AtanValue.lo = N3.frac (1722933816737) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082P08AtanValue.hi = N3.frac (1722933816739) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79885463185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469870350703 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.lo) - (1 : Rat)) = N3.frac (-469870350703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1445493564817528682879 : Int) * (-469870350703 : Int) * (687197293984037306624104202240000 : Int) = (-679194568239741864426117401713937 : Int) * 1250004595902350605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.lo) - (1 : Rat))) = N3.frac (-679194568239741864426117401713937) (687197293984037306624104202240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1722933816737 : Int) * (4294983087400233166400651264 : Int) = (29552518780948183847421875 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P08AtanValue.lo) = N3.frac (29552518780948183847421875) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687197293984037306624104202240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-679194568239741864426117401713937 : Int) * 4294983087400233166400651264 + (29552518780948183847421875 : Int) * 687197293984037306624104202240000) * (687197293984037306624104202240000 : Int) = (-674466165234790155010529901713937 : Int) * 687197293984037306624104202240000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P08AtanValue.lo)) = N3.frac (-674466165234790155010529901713937) (687197293984037306624104202240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319541856163 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879481399389 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879481399389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1445493564817528682879 : Int) * (-1879481399389 : Int) * (2748789175936149226496416808960000 : Int) = (-2716778268011042985334068925360931 : Int) * 1250004595902350605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2716778268011042985334068925360931) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1722933816739 : Int) * (4294983087400233166400651264 : Int) = (29552518780982488727265625 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P08AtanValue.hi) = N3.frac (29552518780982488727265625) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748789175936149226496416808960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2716778268011042985334068925360931 : Int) * 4294983087400233166400651264 + (29552518780982488727265625 : Int) * 2748789175936149226496416808960000) * (2748789175936149226496416808960000 : Int) = (-2697864655991214192548618925360931 : Int) * 2748789175936149226496416808960000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P08AtanValue.hi)) = N3.frac (-2697864655991214192548618925360931) (2748789175936149226496416808960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687197293984037306624104202240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1079141896672 : Int) * 687197293984037306624104202240000 ≤ (-674466165234790155010529901713937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659289800935143504426907769765888 rfl
  have hInt80 : (-674466165234790155010529901713937 : Int) * 1099511627776 < ((-1079141896672 : Int)+1) * 687197293984037306624104202240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27907493048893802197196432474111 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P08AtanValue.lo))) = N3.frac (-1079141896672) 1099511627776 := root129_rdn_cert (-1079141896672 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748789175936149226496416808960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1079141894691 : Int)-1) * 2748789175936149226496416808960000 < (-2697864655991214192548618925360931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359221491987999525733909915500543 rfl
  have hInt84 : (-2697864655991214192548618925360931 : Int) * 1099511627776 ≤ (-1079141894691 : Int) * 2748789175936149226496416808960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2389567683948149700762506893459456 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P08AtanValue.hi))) = N3.frac (-1079141894691) 1099511627776 := root129_rup_cert (-1079141894691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P08.g.lo = N3.frac (-33723184271) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1079141896672 : Int) * 34359738368 = (-33723184271 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P08AtanValue.lo))) = q11EdgeS000G002082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P08.g.hi = N3.frac (-1079141894691) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1079141894691 : Int) * 1099511627776 = (-1079141894691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P08AtanValue.hi))) = q11EdgeS000G002082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P08.l.lo = N3.frac (79885463185) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79885463185 : Int) * 549755813888 = (79885463185 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.lo) = q11EdgeS000G002082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P08.l.hi = N3.frac (319541856163) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319541856163 : Int) * 2199023255552 = (319541856163 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P08LogValue.hi) = q11EdgeS000G002082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P08.a.lo = N3.frac (1722933816737) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722933816737 : Int) * 1099511627776 = (1722933816737 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082P08AtanValue.lo = q11EdgeS000G002082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P08.a.hi = N3.frac (1722933816739) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722933816739 : Int) * 1099511627776 = (1722933816739 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082P08AtanValue.hi = q11EdgeS000G002082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P08_exact : edge (q11EdgeS000G002082X - pinnedEdge 8) q11EdgeS000G002082Y = q11EdgeS000G002082P08 := by
  rw [q11EdgeS000G002082P08U_exact]
  exact q11EdgeS000G002082P08AtU_exact

end Li2Lean.P0.Q11Data
end
