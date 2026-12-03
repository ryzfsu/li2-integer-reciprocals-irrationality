/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082P03U : Rat := ((2224660520500693071279 : Rat) / 1252695406990850011250)
def q11EdgeS001G020082P03LogArgument : Rat := ((4966783161225310296869724211786797774695841 : Rat) / 1569245782695971351237630379794125126562500)
def q11EdgeS001G020082P03AtanArgument : Rat := ((741553506833564357093 : Rat) / 44307924737500000000)
theorem q11EdgeS001G020082P03U_exact : q11EdgeS001G020082X - pinnedEdge 3 = q11EdgeS001G020082P03U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252695406990850011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (20 : Int) * 5010781627963400045000) * (1252695406990850011250 : Int) = (2224660520500693071279 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 3) = N3.frac (2224660520500693071279) (1252695406990850011250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P03U = N3.frac (2224660520500693071279) (1252695406990850011250) := rfl
  have hInt9 : (1252695406990850011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252695406990850011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2224660520500693071279 : Int) * 1252695406990850011250 = (2224660520500693071279 : Int) * 1252695406990850011250 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 3) = q11EdgeS001G020082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P03LogArgument_exact : q11EdgeS001G020082P03U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P03LogArgument := by
  have hBridge1 : q11EdgeS001G020082P03U = N3.frac (2224660520500693071279) (1252695406990850011250) := rfl
  have hInt2 : (1252695406990850011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252695406990850011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1569245782695971351237630379794125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224660520500693071279 : Int) * (2224660520500693071279 : Int) * (1569245782695971351237630379794125126562500 : Int) = (4949114431474414616874567961786797774695841 : Int) * 1252695406990850011250 * 1252695406990850011250 := rfl
  have hBridge6 : (q11EdgeS001G020082P03U * q11EdgeS001G020082P03U) = N3.frac (4949114431474414616874567961786797774695841) (1569245782695971351237630379794125126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03U ^ 2) = (q11EdgeS001G020082P03U * q11EdgeS001G020082P03U) := pow_two q11EdgeS001G020082P03U
  have hBridge8 : (q11EdgeS001G020082P03U ^ 2) = N3.frac (4949114431474414616874567961786797774695841) (1569245782695971351237630379794125126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (1569245782695971351237630379794125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1569245782695971351237630379794125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4949114431474414616874567961786797774695841 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 1569245782695971351237630379794125126562500) * (1569245782695971351237630379794125126562500 : Int) = (4966783161225310296869724211786797774695841 : Int) * 1569245782695971351237630379794125126562500 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P03U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (4966783161225310296869724211786797774695841) (1569245782695971351237630379794125126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P03LogArgument = N3.frac (4966783161225310296869724211786797774695841) (1569245782695971351237630379794125126562500) := rfl
  have hInt23 : (1569245782695971351237630379794125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1569245782695971351237630379794125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4966783161225310296869724211786797774695841 : Int) * 1569245782695971351237630379794125126562500 = (4966783161225310296869724211786797774695841 : Int) * 1569245782695971351237630379794125126562500 := rfl
  have hBridge26 : ((q11EdgeS001G020082P03U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P03AtanArgument_exact : q11EdgeS001G020082P03U / q11EdgeS001G020082Y = q11EdgeS001G020082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P03U = N3.frac (2224660520500693071279) (1252695406990850011250) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (1252695406990850011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44307924737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2224660520500693071279 : Int) * 1002156325592680009 * (44307924737500000000 : Int) = (741553506833564357093 : Int) * 1252695406990850011250 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P03U / q11EdgeS001G020082Y) = N3.frac (741553506833564357093) (44307924737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P03AtanArgument = N3.frac (741553506833564357093) (44307924737500000000) := rfl
  have hInt10 : (44307924737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (44307924737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (741553506833564357093 : Int) * 44307924737500000000 = (741553506833564357093 : Int) * 44307924737500000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P03U / q11EdgeS001G020082Y) = q11EdgeS001G020082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P03LogK : Int := 2
def q11EdgeS001G020082P03LogDown : Rat := ((435004820359 : Rat) / 549755813888)
def q11EdgeS001G020082P03LogUp : Rat := ((870009640719 : Rat) / 1099511627776)
def q11EdgeS001G020082P03LogY : Rat := ((-114750993529 : Rat) / 984760634247)
theorem q11EdgeS001G020082P03LogK_exact : logRed q11EdgeS001G020082P03LogArgument = q11EdgeS001G020082P03LogK := by
  have hBridge1 : q11EdgeS001G020082P03LogArgument = N3.frac (4966783161225310296869724211786797774695841) (1569245782695971351237630379794125126562500) := rfl
  have hInt2 : (1569245782695971351237630379794125126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (224171570340401939560304658140284785490761 : Int) * 4966783161225310296869724211786797774695841 + (-709520199493094971703678453511105708045722 : Int) * 1569245782695971351237630379794125126562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P03LogArgument.num = (4966783161225310296869724211786797774695841 : Int) ∧ q11EdgeS001G020082P03LogArgument.den = (1569245782695971351237630379794125126562500 : Nat) := N3.canonical hInt2 (224171570340401939560304658140284785490761) (-709520199493094971703678453511105708045722) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4966783161225310296869724211786797774695841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4966783161225310296869724211786797774695841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4966783161225310296869724211786797774695841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1569245782695971351237630379794125126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1569245782695971351237630379794125126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1569245782695971351237630379794125126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1569245782695971351237630379794125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3138491565391942702475260759588250253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4966783161225310296869724211786797774695841 : Int) * 1 * (3138491565391942702475260759588250253125000 : Int) = (4966783161225310296869724211786797774695841 : Int) * 1569245782695971351237630379794125126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P03LogArgument / pow2z (1 : Int)) = N3.frac (4966783161225310296869724211786797774695841) (3138491565391942702475260759588250253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3138491565391942702475260759588250253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3138491565391942702475260759588250253124999 rfl
  have hInt41 : (4 : Int) * 3138491565391942702475260759588250253125000 < (4966783161225310296869724211786797774695841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2346383222108160080708129597007392311587522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G020082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4966783161225310296869724211786797774695841 : Int) - (Nat.log2 1569245782695971351237630379794125126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G020082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G020082P03LogDown_exact : rdn (q11EdgeS001G020082P03LogArgument / pow2z q11EdgeS001G020082P03LogK) = q11EdgeS001G020082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogArgument = N3.frac (4966783161225310296869724211786797774695841) (1569245782695971351237630379794125126562500) := rfl
  have hInt10 : (1569245782695971351237630379794125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4966783161225310296869724211786797774695841 : Int) * 1 * (6276983130783885404950521519176500506250000 : Int) = (4966783161225310296869724211786797774695841 : Int) * 1569245782695971351237630379794125126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P03LogArgument / pow2z q11EdgeS001G020082P03LogK) = N3.frac (4966783161225310296869724211786797774695841) (6276983130783885404950521519176500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6276983130783885404950521519176500506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870009640718 : Int) * 6276983130783885404950521519176500506250000 ≤ (4966783161225310296869724211786797774695841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3033024336837100048425834051251027719779616 rfl
  have hInt18 : (4966783161225310296869724211786797774695841 : Int) * 1099511627776 < ((870009640718 : Int)+1) * 6276983130783885404950521519176500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3243958793946785356524687467925472786470383 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P03LogArgument / pow2z q11EdgeS001G020082P03LogK)) = N3.frac (870009640718) 1099511627776 := root129_rdn_cert (870009640718 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P03LogDown = N3.frac (435004820359) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870009640718 : Int) * 549755813888 = (435004820359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P03LogArgument / pow2z q11EdgeS001G020082P03LogK)) = q11EdgeS001G020082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P03LogUp_exact : rup (q11EdgeS001G020082P03LogArgument / pow2z q11EdgeS001G020082P03LogK) = q11EdgeS001G020082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogArgument = N3.frac (4966783161225310296869724211786797774695841) (1569245782695971351237630379794125126562500) := rfl
  have hInt10 : (1569245782695971351237630379794125126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4966783161225310296869724211786797774695841 : Int) * 1 * (6276983130783885404950521519176500506250000 : Int) = (4966783161225310296869724211786797774695841 : Int) * 1569245782695971351237630379794125126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P03LogArgument / pow2z q11EdgeS001G020082P03LogK) = N3.frac (4966783161225310296869724211786797774695841) (6276983130783885404950521519176500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6276983130783885404950521519176500506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870009640719 : Int)-1) * 6276983130783885404950521519176500506250000 < (4966783161225310296869724211786797774695841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3033024336837100048425834051251027719779615 rfl
  have hInt18 : (4966783161225310296869724211786797774695841 : Int) * 1099511627776 ≤ (870009640719 : Int) * 6276983130783885404950521519176500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3243958793946785356524687467925472786470384 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P03LogArgument / pow2z q11EdgeS001G020082P03LogK)) = N3.frac (870009640719) 1099511627776 := root129_rup_cert (870009640719 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P03LogUp = N3.frac (870009640719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870009640719 : Int) * 1099511627776 = (870009640719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P03LogArgument / pow2z q11EdgeS001G020082P03LogK)) = q11EdgeS001G020082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P03LogY_exact : logCoordinate q11EdgeS001G020082P03LogDown = q11EdgeS001G020082P03LogY := by
  have hBridge1 : q11EdgeS001G020082P03LogDown = N3.frac (435004820359) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435004820359 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114750993529 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P03LogDown - (1 : Rat)) = N3.frac (-114750993529) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435004820359 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984760634247 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P03LogDown + (1 : Rat)) = N3.frac (984760634247) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114750993529 : Int) * 549755813888 * (984760634247 : Int) = (-114750993529 : Int) * 549755813888 * (984760634247 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P03LogDown - (1 : Rat)) / (q11EdgeS001G020082P03LogDown + (1 : Rat))) = N3.frac (-114750993529) (984760634247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P03LogDown = ((q11EdgeS001G020082P03LogDown - (1 : Rat)) / (q11EdgeS001G020082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P03LogDown = N3.frac (-114750993529) (984760634247) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt23 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114750993529 : Int) * 984760634247 = (-114750993529 : Int) * 984760634247 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P03LogDown = q11EdgeS001G020082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P03LogH0 : Rat := ((12285168301163821303111705203654187217628558485325161050946057739807071363136358282422958023065925081157758732310345924004 : Rat) / 12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995)
def q11EdgeS001G020082P03LogH1 : Rat := ((4238180517079477902375480470877570021004622994726002262059342464272709567639066663032424893176849 : Rat) / 12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555)
def q11EdgeS001G020082P03LogH2 : Rat := ((2626318998328632699406797662300225620501222711690055861698779650348758304 : Rat) / 13004122189921106743608407744942191643723856291279926028670935756440515395)
def q11EdgeS001G020082P03LogH3 : Rat := ((387226092542119407773110634726741942247633440245 : Rat) / 2681943834023215307734411656905640297641807526231)
def q11EdgeS001G020082P03LogH4 : Rat := ((133158008506557088897428 : Rat) / 1185254286043121200203011)
def q11EdgeS001G020082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P03LogP1 : Rat := ((13167790515892599873841 : Rat) / 969753506762553709257009)
def q11EdgeS001G020082P03LogP2 : Rat := ((173390707070431101530704167371010969116093281 : Rat) / 940421863878270302712066425148731013458815626081)
def q11EdgeS001G020082P03LogP3 : Rat := ((2283172508105934618953276904306759926871108379080681724903387762321 : Rat) / 911977400332129563837472750943997855533880830817033773439260429672451729)
def q11EdgeS001G020082P03LogP4 : Rat := ((30064337298384045983355695639440205387693227481884250961951923179266576369876227893344961 : Rat) / 884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561)
def q11EdgeS001G020082P03LogP5 : Rat := ((395880895544257589206605847130158033127311899718610877489010156447558138500699995072625721849229592392093065201 : Rat) / 857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049)
def q11EdgeS001G020082P03LogP6 : Rat := ((5212876701770744083290377272341858101497065412837186781955905067455282923569631783136105336803328727713153116343230491919343587307041 : Rat) / 831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441)
theorem q11EdgeS001G020082P03LogH6_exact : hsum (q11EdgeS001G020082P03LogY ^ 2) 6 0 = q11EdgeS001G020082P03LogH6 := by
  have hBridge1 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt2 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge6 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge8 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P03LogH5_exact : hsum (q11EdgeS001G020082P03LogY ^ 2) 5 1 = q11EdgeS001G020082P03LogH5 := by
  have hBridge1 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt2 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge6 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge8 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13167790515892599873841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 969753506762553709257009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH6)) = q11EdgeS001G020082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 5 0 q11EdgeS001G020082P03LogH6 q11EdgeS001G020082P03LogH5 q11EdgeS001G020082P03LogH6_exact hBridge32
theorem q11EdgeS001G020082P03LogH4_exact : hsum (q11EdgeS001G020082P03LogY ^ 2) 4 2 = q11EdgeS001G020082P03LogH4 := by
  have hBridge1 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt2 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge6 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge8 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogH4 = N3.frac (133158008506557088897428) (1185254286043121200203011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10667288574388090801827099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13167790515892599873841 : Int) * (1 : Int) * (10667288574388090801827099 : Int) = (13167790515892599873841 : Int) * 969753506762553709257009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH5) = N3.frac (13167790515892599873841) (10667288574388090801827099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10667288574388090801827099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1185254286043121200203011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10667288574388090801827099 + (13167790515892599873841 : Int) * 9) * (1185254286043121200203011 : Int) = (133158008506557088897428 : Int) * 9 * 10667288574388090801827099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH5)) = N3.frac (133158008506557088897428) (1185254286043121200203011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1185254286043121200203011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1185254286043121200203011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133158008506557088897428 : Int) * 1185254286043121200203011 = (133158008506557088897428 : Int) * 1185254286043121200203011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH5)) = q11EdgeS001G020082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 4 1 q11EdgeS001G020082P03LogH5 q11EdgeS001G020082P03LogH4 q11EdgeS001G020082P03LogH5_exact hBridge32
theorem q11EdgeS001G020082P03LogH3_exact : hsum (q11EdgeS001G020082P03LogY ^ 2) 3 3 = q11EdgeS001G020082P03LogH3 := by
  have hBridge1 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt2 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge6 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge8 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogH3 = N3.frac (387226092542119407773110634726741942247633440245) (2681943834023215307734411656905640297641807526231) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P03LogH4 = N3.frac (133158008506557088897428) (1185254286043121200203011) := rfl
  have hInt19 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1185254286043121200203011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383134833431887901104915950986520042520258218033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13167790515892599873841 : Int) * (133158008506557088897428 : Int) * (383134833431887901104915950986520042520258218033 : Int) = (584465587175929524027811962888842818196460316 : Int) * 969753506762553709257009 * 1185254286043121200203011 := rfl
  have hBridge23 : ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH4) = N3.frac (584465587175929524027811962888842818196460316) (383134833431887901104915950986520042520258218033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383134833431887901104915950986520042520258218033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2681943834023215307734411656905640297641807526231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 383134833431887901104915950986520042520258218033 + (584465587175929524027811962888842818196460316 : Int) * 7) * (2681943834023215307734411656905640297641807526231 : Int) = (387226092542119407773110634726741942247633440245 : Int) * 7 * 383134833431887901104915950986520042520258218033 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH4)) = N3.frac (387226092542119407773110634726741942247633440245) (2681943834023215307734411656905640297641807526231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2681943834023215307734411656905640297641807526231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2681943834023215307734411656905640297641807526231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387226092542119407773110634726741942247633440245 : Int) * 2681943834023215307734411656905640297641807526231 = (387226092542119407773110634726741942247633440245 : Int) * 2681943834023215307734411656905640297641807526231 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH4)) = q11EdgeS001G020082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 3 2 q11EdgeS001G020082P03LogH4 q11EdgeS001G020082P03LogH3 q11EdgeS001G020082P03LogH4_exact hBridge32
theorem q11EdgeS001G020082P03LogH2_exact : hsum (q11EdgeS001G020082P03LogY ^ 2) 2 4 = q11EdgeS001G020082P03LogH2 := by
  have hBridge1 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt2 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge6 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge8 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogH2 = N3.frac (2626318998328632699406797662300225620501222711690055861698779650348758304) (13004122189921106743608407744942191643723856291279926028670935756440515395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P03LogH3 = N3.frac (387226092542119407773110634726741942247633440245) (2681943834023215307734411656905640297641807526231) := rfl
  have hInt19 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2681943834023215307734411656905640297641807526231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2600824437984221348721681548988438328744771258255985205734187151288103079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13167790515892599873841 : Int) * (387226092542119407773110634726741942247633440245 : Int) * (2600824437984221348721681548988438328744771258255985205734187151288103079 : Int) = (5098912068882270137023222662357458351290290686814131192918499812131045 : Int) * 969753506762553709257009 * 2681943834023215307734411656905640297641807526231 := rfl
  have hBridge23 : ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH3) = N3.frac (5098912068882270137023222662357458351290290686814131192918499812131045) (2600824437984221348721681548988438328744771258255985205734187151288103079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2600824437984221348721681548988438328744771258255985205734187151288103079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13004122189921106743608407744942191643723856291279926028670935756440515395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2600824437984221348721681548988438328744771258255985205734187151288103079 + (5098912068882270137023222662357458351290290686814131192918499812131045 : Int) * 5) * (13004122189921106743608407744942191643723856291279926028670935756440515395 : Int) = (2626318998328632699406797662300225620501222711690055861698779650348758304 : Int) * 5 * 2600824437984221348721681548988438328744771258255985205734187151288103079 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH3)) = N3.frac (2626318998328632699406797662300225620501222711690055861698779650348758304) (13004122189921106743608407744942191643723856291279926028670935756440515395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13004122189921106743608407744942191643723856291279926028670935756440515395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13004122189921106743608407744942191643723856291279926028670935756440515395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2626318998328632699406797662300225620501222711690055861698779650348758304 : Int) * 13004122189921106743608407744942191643723856291279926028670935756440515395 = (2626318998328632699406797662300225620501222711690055861698779650348758304 : Int) * 13004122189921106743608407744942191643723856291279926028670935756440515395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH3)) = q11EdgeS001G020082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 2 3 q11EdgeS001G020082P03LogH3 q11EdgeS001G020082P03LogH2 q11EdgeS001G020082P03LogH3_exact hBridge32
theorem q11EdgeS001G020082P03LogH1_exact : hsum (q11EdgeS001G020082P03LogY ^ 2) 1 5 = q11EdgeS001G020082P03LogH1 := by
  have hBridge1 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt2 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge6 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge8 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogH1 = N3.frac (4238180517079477902375480470877570021004622994726002262059342464272709567639066663032424893176849) (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P03LogH2 = N3.frac (2626318998328632699406797662300225620501222711690055861698779650348758304) (13004122189921106743608407744942191643723856291279926028670935756440515395) := rfl
  have hInt19 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13004122189921106743608407744942191643723856291279926028670935756440515395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13167790515892599873841 : Int) * (2626318998328632699406797662300225620501222711690055861698779650348758304 : Int) * (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 : Int) = (34582818397900322518742035421509618876902985079620124531138130244983969297283646313801401125664 : Int) * 969753506762553709257009 * 13004122189921106743608407744942191643723856291279926028670935756440515395 := rfl
  have hBridge23 : ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH2) = N3.frac (34582818397900322518742035421509618876902985079620124531138130244983969297283646313801401125664) (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 + (34582818397900322518742035421509618876902985079620124531138130244983969297283646313801401125664 : Int) * 3) * (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 : Int) = (4238180517079477902375480470877570021004622994726002262059342464272709567639066663032424893176849 : Int) * 3 * 12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH2)) = N3.frac (4238180517079477902375480470877570021004622994726002262059342464272709567639066663032424893176849) (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4238180517079477902375480470877570021004622994726002262059342464272709567639066663032424893176849 : Int) * 12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 = (4238180517079477902375480470877570021004622994726002262059342464272709567639066663032424893176849 : Int) * 12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH2)) = q11EdgeS001G020082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 1 4 q11EdgeS001G020082P03LogH2 q11EdgeS001G020082P03LogH1 q11EdgeS001G020082P03LogH2_exact hBridge32
theorem q11EdgeS001G020082P03LogH0_exact : hsum (q11EdgeS001G020082P03LogY ^ 2) 0 6 = q11EdgeS001G020082P03LogH0 := by
  have hBridge1 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt2 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge6 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge8 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P03LogH0 = N3.frac (12285168301163821303111705203654187217628558485325161050946057739807071363136358282422958023065925081157758732310345924004) (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P03LogH1 = N3.frac (4238180517079477902375480470877570021004622994726002262059342464272709567639066663032424893176849) (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555) := rfl
  have hInt19 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13167790515892599873841 : Int) * (4238180517079477902375480470877570021004622994726002262059342464272709567639066663032424893176849 : Int) * (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 : Int) = (55807473217439944018912473834419901431350103716409317815383751295663361122572687558824930205469731797929198319101907009 : Int) * 969753506762553709257009 * 12610793096044732739570215306368181206383160028939146412584613002083176795025349050155870476153555 := rfl
  have hBridge23 : ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH1) = N3.frac (55807473217439944018912473834419901431350103716409317815383751295663361122572687558824930205469731797929198319101907009) (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 + (55807473217439944018912473834419901431350103716409317815383751295663361122572687558824930205469731797929198319101907009 : Int) * 1) * (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 : Int) = (12285168301163821303111705203654187217628558485325161050946057739807071363136358282422958023065925081157758732310345924004 : Int) * 1 * 12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH1)) = N3.frac (12285168301163821303111705203654187217628558485325161050946057739807071363136358282422958023065925081157758732310345924004) (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12285168301163821303111705203654187217628558485325161050946057739807071363136358282422958023065925081157758732310345924004 : Int) * 12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 = (12285168301163821303111705203654187217628558485325161050946057739807071363136358282422958023065925081157758732310345924004 : Int) * 12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P03LogY ^ 2) * q11EdgeS001G020082P03LogH1)) = q11EdgeS001G020082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 0 5 q11EdgeS001G020082P03LogH1 q11EdgeS001G020082P03LogH0 q11EdgeS001G020082P03LogH1_exact hBridge32
theorem q11EdgeS001G020082P03LogP0_exact : (q11EdgeS001G020082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P03LogP0 := by
  have hBridge1 : q11EdgeS001G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P03LogP1_exact : (q11EdgeS001G020082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P03LogP1 := by
  have hBridge1 : q11EdgeS001G020082P03LogP1 = N3.frac (13167790515892599873841) (969753506762553709257009) := rfl
  have hBridge2 : q11EdgeS001G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt4 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge8 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge10 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13167790515892599873841 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 1 * 969753506762553709257009 := rfl
  have hBridge15 : (q11EdgeS001G020082P03LogP0 * (q11EdgeS001G020082P03LogY ^ 2)) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13167790515892599873841 : Int) * 969753506762553709257009 = (13167790515892599873841 : Int) * 969753506762553709257009 := rfl
  have hBridge19 : (q11EdgeS001G020082P03LogP0 * (q11EdgeS001G020082P03LogY ^ 2)) = q11EdgeS001G020082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 0 q11EdgeS001G020082P03LogP0 q11EdgeS001G020082P03LogP1 q11EdgeS001G020082P03LogP0_exact hBridge19
theorem q11EdgeS001G020082P03LogP2_exact : (q11EdgeS001G020082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P03LogP2 := by
  have hBridge1 : q11EdgeS001G020082P03LogP2 = N3.frac (173390707070431101530704167371010969116093281) (940421863878270302712066425148731013458815626081) := rfl
  have hBridge2 : q11EdgeS001G020082P03LogP1 = N3.frac (13167790515892599873841) (969753506762553709257009) := rfl
  have hBridge3 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt4 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge8 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge10 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge9.trans hBridge8
  have hInt11 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (940421863878270302712066425148731013458815626081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13167790515892599873841 : Int) * (13167790515892599873841 : Int) * (940421863878270302712066425148731013458815626081 : Int) = (173390707070431101530704167371010969116093281 : Int) * 969753506762553709257009 * 969753506762553709257009 := rfl
  have hBridge15 : (q11EdgeS001G020082P03LogP1 * (q11EdgeS001G020082P03LogY ^ 2)) = N3.frac (173390707070431101530704167371010969116093281) (940421863878270302712066425148731013458815626081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (940421863878270302712066425148731013458815626081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (940421863878270302712066425148731013458815626081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173390707070431101530704167371010969116093281 : Int) * 940421863878270302712066425148731013458815626081 = (173390707070431101530704167371010969116093281 : Int) * 940421863878270302712066425148731013458815626081 := rfl
  have hBridge19 : (q11EdgeS001G020082P03LogP1 * (q11EdgeS001G020082P03LogY ^ 2)) = q11EdgeS001G020082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 1 q11EdgeS001G020082P03LogP1 q11EdgeS001G020082P03LogP2 q11EdgeS001G020082P03LogP1_exact hBridge19
theorem q11EdgeS001G020082P03LogP3_exact : (q11EdgeS001G020082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P03LogP3 := by
  have hBridge1 : q11EdgeS001G020082P03LogP3 = N3.frac (2283172508105934618953276904306759926871108379080681724903387762321) (911977400332129563837472750943997855533880830817033773439260429672451729) := rfl
  have hBridge2 : q11EdgeS001G020082P03LogP2 = N3.frac (173390707070431101530704167371010969116093281) (940421863878270302712066425148731013458815626081) := rfl
  have hBridge3 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt4 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge8 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge10 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge9.trans hBridge8
  have hInt11 : (940421863878270302712066425148731013458815626081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (911977400332129563837472750943997855533880830817033773439260429672451729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173390707070431101530704167371010969116093281 : Int) * (13167790515892599873841 : Int) * (911977400332129563837472750943997855533880830817033773439260429672451729 : Int) = (2283172508105934618953276904306759926871108379080681724903387762321 : Int) * 940421863878270302712066425148731013458815626081 * 969753506762553709257009 := rfl
  have hBridge15 : (q11EdgeS001G020082P03LogP2 * (q11EdgeS001G020082P03LogY ^ 2)) = N3.frac (2283172508105934618953276904306759926871108379080681724903387762321) (911977400332129563837472750943997855533880830817033773439260429672451729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (911977400332129563837472750943997855533880830817033773439260429672451729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (911977400332129563837472750943997855533880830817033773439260429672451729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2283172508105934618953276904306759926871108379080681724903387762321 : Int) * 911977400332129563837472750943997855533880830817033773439260429672451729 = (2283172508105934618953276904306759926871108379080681724903387762321 : Int) * 911977400332129563837472750943997855533880830817033773439260429672451729 := rfl
  have hBridge19 : (q11EdgeS001G020082P03LogP2 * (q11EdgeS001G020082P03LogY ^ 2)) = q11EdgeS001G020082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 2 q11EdgeS001G020082P03LogP2 q11EdgeS001G020082P03LogP3 q11EdgeS001G020082P03LogP2_exact hBridge19
theorem q11EdgeS001G020082P03LogP4_exact : (q11EdgeS001G020082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P03LogP4 := by
  have hBridge1 : q11EdgeS001G020082P03LogP4 = N3.frac (30064337298384045983355695639440205387693227481884250961951923179266576369876227893344961) (884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561) := rfl
  have hBridge2 : q11EdgeS001G020082P03LogP3 = N3.frac (2283172508105934618953276904306759926871108379080681724903387762321) (911977400332129563837472750943997855533880830817033773439260429672451729) := rfl
  have hBridge3 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt4 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge8 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge10 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge9.trans hBridge8
  have hInt11 : (911977400332129563837472750943997855533880830817033773439260429672451729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2283172508105934618953276904306759926871108379080681724903387762321 : Int) * (13167790515892599873841 : Int) * (884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561 : Int) = (30064337298384045983355695639440205387693227481884250961951923179266576369876227893344961 : Int) * 911977400332129563837472750943997855533880830817033773439260429672451729 * 969753506762553709257009 := rfl
  have hBridge15 : (q11EdgeS001G020082P03LogP3 * (q11EdgeS001G020082P03LogY ^ 2)) = N3.frac (30064337298384045983355695639440205387693227481884250961951923179266576369876227893344961) (884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30064337298384045983355695639440205387693227481884250961951923179266576369876227893344961 : Int) * 884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561 = (30064337298384045983355695639440205387693227481884250961951923179266576369876227893344961 : Int) * 884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561 := rfl
  have hBridge19 : (q11EdgeS001G020082P03LogP3 * (q11EdgeS001G020082P03LogY ^ 2)) = q11EdgeS001G020082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 3 q11EdgeS001G020082P03LogP3 q11EdgeS001G020082P03LogP4 q11EdgeS001G020082P03LogP3_exact hBridge19
theorem q11EdgeS001G020082P03LogP5_exact : (q11EdgeS001G020082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P03LogP5 := by
  have hBridge1 : q11EdgeS001G020082P03LogP5 = N3.frac (395880895544257589206605847130158033127311899718610877489010156447558138500699995072625721849229592392093065201) (857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049) := rfl
  have hBridge2 : q11EdgeS001G020082P03LogP4 = N3.frac (30064337298384045983355695639440205387693227481884250961951923179266576369876227893344961) (884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561) := rfl
  have hBridge3 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt4 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge8 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge10 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge9.trans hBridge8
  have hInt11 : (884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30064337298384045983355695639440205387693227481884250961951923179266576369876227893344961 : Int) * (13167790515892599873841 : Int) * (857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049 : Int) = (395880895544257589206605847130158033127311899718610877489010156447558138500699995072625721849229592392093065201 : Int) * 884393282060279958359469644862184136551546287743784293869570262483755255755024478842100007418561 * 969753506762553709257009 := rfl
  have hBridge15 : (q11EdgeS001G020082P03LogP4 * (q11EdgeS001G020082P03LogY ^ 2)) = N3.frac (395880895544257589206605847130158033127311899718610877489010156447558138500699995072625721849229592392093065201) (857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395880895544257589206605847130158033127311899718610877489010156447558138500699995072625721849229592392093065201 : Int) * 857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049 = (395880895544257589206605847130158033127311899718610877489010156447558138500699995072625721849229592392093065201 : Int) * 857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049 := rfl
  have hBridge19 : (q11EdgeS001G020082P03LogP4 * (q11EdgeS001G020082P03LogY ^ 2)) = q11EdgeS001G020082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 4 q11EdgeS001G020082P03LogP4 q11EdgeS001G020082P03LogP5 q11EdgeS001G020082P03LogP4_exact hBridge19
theorem q11EdgeS001G020082P03LogP6_exact : (q11EdgeS001G020082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P03LogP6 := by
  have hBridge1 : q11EdgeS001G020082P03LogP6 = N3.frac (5212876701770744083290377272341858101497065412837186781955905067455282923569631783136105336803328727713153116343230491919343587307041) (831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441) := rfl
  have hBridge2 : q11EdgeS001G020082P03LogP5 = N3.frac (395880895544257589206605847130158033127311899718610877489010156447558138500699995072625721849229592392093065201) (857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049) := rfl
  have hBridge3 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hInt4 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge8 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge10 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge9.trans hBridge8
  have hInt11 : (857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395880895544257589206605847130158033127311899718610877489010156447558138500699995072625721849229592392093065201 : Int) * (13167790515892599873841 : Int) * (831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441 : Int) = (5212876701770744083290377272341858101497065412837186781955905067455282923569631783136105336803328727713153116343230491919343587307041 : Int) * 857643486635200770637676373260087578019025003385548822842930383609890950790577171587874268849954011513546486799385944049 * 969753506762553709257009 := rfl
  have hBridge15 : (q11EdgeS001G020082P03LogP5 * (q11EdgeS001G020082P03LogY ^ 2)) = N3.frac (5212876701770744083290377272341858101497065412837186781955905067455282923569631783136105336803328727713153116343230491919343587307041) (831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5212876701770744083290377272341858101497065412837186781955905067455282923569631783136105336803328727713153116343230491919343587307041 : Int) * 831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441 = (5212876701770744083290377272341858101497065412837186781955905067455282923569631783136105336803328727713153116343230491919343587307041 : Int) * 831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441 := rfl
  have hBridge19 : (q11EdgeS001G020082P03LogP5 * (q11EdgeS001G020082P03LogY ^ 2)) = q11EdgeS001G020082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03LogY ^ 2) 5 q11EdgeS001G020082P03LogP5 q11EdgeS001G020082P03LogP6 q11EdgeS001G020082P03LogP5_exact hBridge19
def q11EdgeS001G020082P03LogPositive : QI := ⟨((633416152009 : Rat) / 549755813888), ((1266832304023 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082P03LogPositive_exact : logPos q11EdgeS001G020082P03LogArgument q11EdgeS001G020082P03LogK = q11EdgeS001G020082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P03LogArgument q11EdgeS001G020082P03LogK q11EdgeS001G020082P03LogDown q11EdgeS001G020082P03LogUp q11EdgeS001G020082P03LogY q11EdgeS001G020082P03LogH0 q11EdgeS001G020082P03LogP6 q11EdgeS001G020082P03LogPositive
    q11EdgeS001G020082P03LogDown_exact q11EdgeS001G020082P03LogUp_exact q11EdgeS001G020082P03LogY_exact q11EdgeS001G020082P03LogH0_exact q11EdgeS001G020082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P03LogDown = N3.frac (435004820359) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082P03LogUp = N3.frac (870009640719) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P03LogY = N3.frac (-114750993529) (984760634247) := rfl
  have hBridge7 : q11EdgeS001G020082P03LogH0 = N3.frac (12285168301163821303111705203654187217628558485325161050946057739807071363136358282422958023065925081157758732310345924004) (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995) := rfl
  have hBridge8 : q11EdgeS001G020082P03LogP6 = N3.frac (5212876701770744083290377272341858101497065412837186781955905067455282923569631783136105336803328727713153116343230491919343587307041) (831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435004820359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435004820358 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984760634247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984760634246 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114750993529 : Int) * 1 < (0 : Int) * 984760634247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114750993528 rfl
  have hBridge16 : q11EdgeS001G020082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082P03LogY) = N3.frac (114750993529) (984760634247) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114750993529) (984760634247))
  have hInt18 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114750993529 : Int) * (12285168301163821303111705203654187217628558485325161050946057739807071363136358282422958023065925081157758732310345924004 : Int) * (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 : Int) = (-1409735268229525581522283631388677264563849229475145597217993911028661611699701458410942410545876601728332772119487748345134529770116 : Int) * 984760634247 * 12229360827946381359092792729819767316197208381608751733130673988511408002013785594864133092860455349359829533991244016995 := rfl
  have hBridge22 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0) = N3.frac (-1409735268229525581522283631388677264563849229475145597217993911028661611699701458410942410545876601728332772119487748345134529770116) (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1409735268229525581522283631388677264563849229475145597217993911028661611699701458410942410545876601728332772119487748345134529770116 : Int) * (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 : Int) = (-2819470536459051163044567262777354529127698458950291194435987822057323223399402916821884821091753203456665544238975496690269059540232 : Int) * 1 * 12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) = N3.frac (-2819470536459051163044567262777354529127698458950291194435987822057323223399402916821884821091753203456665544238975496690269059540232) (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (819028155873901393409472484050576779944210798884185019992688553965657917481404874974758264799002950069074273707783125110251113583721855967235251395132685927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114750993529 : Int) * (5212876701770744083290377272341858101497065412837186781955905067455282923569631783136105336803328727713153116343230491919343587307041 : Int) * (819028155873901393409472484050576779944210798884185019992688553965657917481404874974758264799002950069074273707783125110251113583721855967235251395132685927 : Int) = (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689 : Int) * 984760634247 * 831702778716549312293574891128379307082964803033234077920584035774193691667389532482990227121227882033849645989628645686513945376854809835089441 := rfl
  have hBridge32 : ((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) = N3.frac (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689) (819028155873901393409472484050576779944210798884185019992688553965657917481404874974758264799002950069074273707783125110251113583721855967235251395132685927) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984760634247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114750993529 : Int) * (-114750993529 : Int) * (969753506762553709257009 : Int) = (13167790515892599873841 : Int) * 984760634247 * 984760634247 := rfl
  have hBridge37 : (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) = N3.frac (13167790515892599873841) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082P03LogY ^ 2) = (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogY) := pow_two q11EdgeS001G020082P03LogY
  have hBridge39 : (q11EdgeS001G020082P03LogY ^ 2) = N3.frac (13167790515892599873841) (969753506762553709257009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 969753506762553709257009 - (13167790515892599873841 : Int) * 1) * (969753506762553709257009 : Int) = (956585716246661109383168 : Int) * 1 * 969753506762553709257009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2)) = N3.frac (956585716246661109383168) (969753506762553709257009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (819028155873901393409472484050576779944210798884185019992688553965657917481404874974758264799002950069074273707783125110251113583721855967235251395132685927 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (969753506762553709257009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (807906988373131484149863979212870980414462252449855252366492305205028123454743761289338221920995327845684477307435255413970021970649344303930707843485794304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (956585716246661109383168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689 : Int) * 969753506762553709257009 * (807906988373131484149863979212870980414462252449855252366492305205028123454743761289338221920995327845684477307435255413970021970649344303930707843485794304 : Int) = (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689 : Int) * 819028155873901393409472484050576779944210798884185019992688553965657917481404874974758264799002950069074273707783125110251113583721855967235251395132685927 * (956585716246661109383168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))) = N3.frac (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689) (807906988373131484149863979212870980414462252449855252366492305205028123454743761289338221920995327845684477307435255413970021970649344303930707843485794304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (807906988373131484149863979212870980414462252449855252366492305205028123454743761289338221920995327845684477307435255413970021970649344303930707843485794304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689 : Int) * (403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152 : Int) = (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689 : Int) * 1 * 807906988373131484149863979212870980414462252449855252366492305205028123454743761289338221920995327845684477307435255413970021970649344303930707843485794304 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2)))) = N3.frac (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689) (403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G020082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G020082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G020082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((870009640719 : Int) * 549755813888 - (435004820359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G020082P03LogUp - q11EdgeS001G020082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870009640718 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435004820359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (870009640718 : Int) = (1 : Int) * 1099511627776 * (435004820359 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082P03LogUp - q11EdgeS001G020082P03LogDown) / q11EdgeS001G020082P03LogDown) = N3.frac (1) (870009640718) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2819470536459051163044567262777354529127698458950291194435987822057323223399402916821884821091753203456665544238975496690269059540232 : Int) * 403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152 - (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689 : Int) * 12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765) * (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) = (-36410380774723330810908696439206039489489666913545639639005444638780649588232779467554671125351946070925101268393709088775356241545840986452024742989142812441 : Int) * 12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 * 403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) = N3.frac (-36410380774723330810908696439206039489489666913545639639005444638780649588232779467554671125351946070925101268393709088775356241545840986452024742989142812441) (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36410380774723330810908696439206039489489666913545639639005444638780649588232779467554671125351946070925101268393709088775356241545840986452024742989142812441 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520) * (14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 : Int) = (17088796893720533557623073754658367241385439300634749150156791422196931644800467415027674506240561302388590163757501501560934324829588709949007037319136538089758460852428343 : Int) * 155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) + ((q11EdgeS001G020082P03LogK : Rat) * L2.lo)) = N3.frac (17088796893720533557623073754658367241385439300634749150156791422196931644800467415027674506240561302388590163757501501560934324829588709949007037319136538089758460852428343) (14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2819470536459051163044567262777354529127698458950291194435987822057323223399402916821884821091753203456665544238975496690269059540232 : Int) * 403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152 + (598182780672369517143169119406469229680725978400969733946786396358899479259403018327563954829781140379471836221688226321192082776997908327137689 : Int) * 12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765) * (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) = (-36410380774262730069790971911005799267546685606691480635636697943641624063036426868524930801239721825706169790301515774884656307278523082713736353577246791911 : Int) * 12042993125363895549688756429143824572296323922003858766923722999857079335458086555635875890317083757300809697317019903520540247027765 * 403953494186565742074931989606435490207231126224927626183246152602514061727371880644669110960497663922842238653717627706985010985324672151965353921742897152 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) = N3.frac (-36410380774262730069790971911005799267546685606691480635636697943641624063036426868524930801239721825706169790301515774884656307278523082713736353577246791911) (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870009640718 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36410380774262730069790971911005799267546685606691480635636697943641624063036426868524930801239721825706169790301515774884656307278523082713736353577246791911 : Int) * 870009640718 + (1 : Int) * 155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520) * (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) = (-36410380774083971021634357446225386454780448597911180441155701622217881666377786542465860444343693534032938115318105339060528434689128077032920696523514583271 : Int) * 155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 * 870009640718 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) + ((q11EdgeS001G020082P03LogUp - q11EdgeS001G020082P03LogDown) / q11EdgeS001G020082P03LogDown)) = N3.frac (-36410380774083971021634357446225386454780448597911180441155701622217881666377786542465860444343693534032938115318105339060528434689128077032920696523514583271) (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36410380774083971021634357446225386454780448597911180441155701622217881666377786542465860444343693534032938115318105339060528434689128077032920696523514583271 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520) * (14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 : Int) = (17088796893781507658650122169222910837281866068711780717282999821374097839145569006385167573842559525215410381702141370386409667639273032568777326256164300190647029970903497 : Int) * 155522095261827810698848815998477663729783983596597136080549768751967913765038174048197607719791600610294261881681286667189229229349998778506661259871015403520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) + ((q11EdgeS001G020082P03LogUp - q11EdgeS001G020082P03LogDown) / q11EdgeS001G020082P03LogDown)) + ((q11EdgeS001G020082P03LogK : Rat) * L2.hi)) = N3.frac (17088796893781507658650122169222910837281866068711780717282999821374097839145569006385167573842559525215410381702141370386409667639273032568777326256164300190647029970903497) (14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266832304018 : Int) * 14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 ≤ (17088796893720533557623073754658367241385439300634749150156791422196931644800467415027674506240561302388590163757501501560934324829588709949007037319136538089758460852428343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4071983345627217973190335875149025735466211640289350669424972414294438021070013781998518928638885576767721773593683342328342269095083817055655824464614886521859934328455168 rfl
  have hInt115 : (17088796893720533557623073754658367241385439300634749150156791422196931644800467415027674506240561302388590163757501501560934324829588709949007037319136538089758460852428343 : Int) * 1099511627776 < ((1266832304018 : Int)+1) * 14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10759759442861914974621631592967511714349918387157123032104508400827013715860659249636537349569999674305568277073248445848120784546235341356005443757337113478140065671544831 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) + ((q11EdgeS001G020082P03LogK : Rat) * L2.lo))) = N3.frac (1266832304018) 1099511627776 := root129_rdn_cert (1266832304018 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266832304023 : Int)-1) * 14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 < (17088796893781507658650122169222910837281866068711780717282999821374097839145569006385167573842559525215410381702141370386409667639273032568777326256164300190647029970903497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11786745264098961884563861341279425606557503259577063273596230509070448078912497949166968706379602554892628797331467619250116994901374291762250218427279053967961903880732671 rfl
  have hInt119 : (17088796893781507658650122169222910837281866068711780717282999821374097839145569006385167573842559525215410381702141370386409667639273032568777326256164300190647029970903497 : Int) * 1099511627776 ≤ (1266832304023 : Int) * 14831742788489132947811967468116537449816130027446473701529480815121451736930673031635056278208885251073290050666931788176463053641319158411661268221952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3044997524390171063248106126837111843258626767869410427933250306051003658018175082468087571829282696180661253335464168926346058739944866649411049794672946032038096119267328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) + ((q11EdgeS001G020082P03LogUp - q11EdgeS001G020082P03LogDown) / q11EdgeS001G020082P03LogDown)) + ((q11EdgeS001G020082P03LogK : Rat) * L2.hi))) = N3.frac (1266832304023) 1099511627776 := root129_rup_cert (1266832304023 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082P03LogPositive.lo = N3.frac (633416152009) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G020082P03LogPositive.hi = N3.frac (1266832304023) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266832304018 : Int) * 549755813888 = (633416152009 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) + ((q11EdgeS001G020082P03LogK : Rat) * L2.lo))) = q11EdgeS001G020082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266832304023 : Int) * 1099511627776 = (1266832304023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082P03LogY * q11EdgeS001G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P03LogY) * q11EdgeS001G020082P03LogP6) / ((1 : Rat) - (q11EdgeS001G020082P03LogY ^ 2))))) + ((q11EdgeS001G020082P03LogUp - q11EdgeS001G020082P03LogDown) / q11EdgeS001G020082P03LogDown)) + ((q11EdgeS001G020082P03LogK : Rat) * L2.hi))) = q11EdgeS001G020082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082P03LogValue : QI := ⟨((633416152009 : Rat) / 549755813888), ((1266832304023 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082P03LogValue_exact : logI q11EdgeS001G020082P03LogArgument = q11EdgeS001G020082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P03LogArgument q11EdgeS001G020082P03LogK q11EdgeS001G020082P03LogPositive q11EdgeS001G020082P03LogValue q11EdgeS001G020082P03LogK_exact q11EdgeS001G020082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P03LogArgument = N3.frac (4966783161225310296869724211786797774695841) (1569245782695971351237630379794125126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1569245782695971351237630379794125126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1569245782695971351237630379794125126562499 rfl
  have hInt7 : (0 : Int) * 1569245782695971351237630379794125126562500 < (4966783161225310296869724211786797774695841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4966783161225310296869724211786797774695840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P03LogPositive.lo = N3.frac (633416152009) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G020082P03LogPositive.hi = N3.frac (1266832304023) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082P03LogValue.lo = N3.frac (633416152009) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G020082P03LogValue.hi = N3.frac (1266832304023) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633416152009 : Int) * 549755813888 = (633416152009 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G020082P03LogPositive.lo = q11EdgeS001G020082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1266832304023 : Int) * 1099511627776 = (1266832304023 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082P03LogPositive.hi = q11EdgeS001G020082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P03AtanMagnitude : Rat := ((741553506833564357093 : Rat) / 44307924737500000000)
def q11EdgeS001G020082P03AtanReduced : Rat := ((44307924737500000000 : Rat) / 741553506833564357093)
def q11EdgeS001G020082P03AtanRatio : Rat := ((44307924737500000000 : Rat) / 741553506833564357093)
def q11EdgeS001G020082P03AtanDown : Rat := ((8211996505 : Rat) / 137438953472)
def q11EdgeS001G020082P03AtanUp : Rat := ((65695972041 : Rat) / 1099511627776)
def q11EdgeS001G020082P03AtanIndex : Nat := 0
theorem q11EdgeS001G020082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P03AtanArgument = q11EdgeS001G020082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P03AtanArgument = N3.frac (741553506833564357093) (44307924737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44307924737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44307924737499999999 rfl
  have hInt5 : (0 : Int) * 44307924737500000000 ≤ (741553506833564357093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741553506833564357093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P03AtanMagnitude = N3.frac (741553506833564357093) (44307924737500000000) := rfl
  have hInt8 : (44307924737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44307924737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741553506833564357093 : Int) * 44307924737500000000 = (741553506833564357093 : Int) * 44307924737500000000 := rfl
  have hBridge11 : q11EdgeS001G020082P03AtanArgument = q11EdgeS001G020082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P03AtanMagnitude = q11EdgeS001G020082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P03AtanMagnitude = N3.frac (741553506833564357093) (44307924737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44307924737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44307924737499999999 rfl
  have hInt5 : (1 : Int) * 44307924737500000000 < (741553506833564357093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697245582096064357092 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (44307924737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 44307924737500000000 * (741553506833564357093 : Int) = (44307924737500000000 : Int) * 1 * (741553506833564357093 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P03AtanMagnitude) = N3.frac (44307924737500000000) (741553506833564357093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P03AtanReduced = N3.frac (44307924737500000000) (741553506833564357093) := rfl
  have hInt14 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (44307924737500000000 : Int) * 741553506833564357093 = (44307924737500000000 : Int) * 741553506833564357093 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P03AtanMagnitude) = q11EdgeS001G020082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P03AtanIndex_exact : atIdx q11EdgeS001G020082P03AtanReduced = q11EdgeS001G020082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P03AtanReduced = N3.frac (44307924737500000000) (741553506833564357093) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (741553506833564357093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741553506833564357092 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (44307924737500000000 : Int) * 8 < (1 : Int) * 741553506833564357093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387090108933564357092 rfl
  have hBridge13 : q11EdgeS001G020082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P03AtanIndex]
theorem q11EdgeS001G020082P03AtanRatio_exact : (q11EdgeS001G020082P03AtanReduced - (q11EdgeS001G020082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P03AtanReduced * ((q11EdgeS001G020082P03AtanIndex : Rat) / 4)) = q11EdgeS001G020082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P03AtanReduced = N3.frac (44307924737500000000) (741553506833564357093) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((44307924737500000000 : Int) * 1 - (0 : Int) * 741553506833564357093) * (741553506833564357093 : Int) = (44307924737500000000 : Int) * 741553506833564357093 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P03AtanReduced - ((q11EdgeS001G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (44307924737500000000) (741553506833564357093) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44307924737500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 741553506833564357093 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P03AtanReduced * ((q11EdgeS001G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P03AtanReduced * ((q11EdgeS001G020082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (44307924737500000000 : Int) * 1 * (741553506833564357093 : Int) = (44307924737500000000 : Int) * 741553506833564357093 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P03AtanReduced - ((q11EdgeS001G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P03AtanReduced * ((q11EdgeS001G020082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (44307924737500000000) (741553506833564357093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P03AtanRatio = N3.frac (44307924737500000000) (741553506833564357093) := rfl
  have hInt35 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (741553506833564357093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (44307924737500000000 : Int) * 741553506833564357093 = (44307924737500000000 : Int) * 741553506833564357093 := rfl
  have hBridge38 : ((q11EdgeS001G020082P03AtanReduced - ((q11EdgeS001G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P03AtanReduced * ((q11EdgeS001G020082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P03AtanDown_exact : rdn q11EdgeS001G020082P03AtanRatio = q11EdgeS001G020082P03AtanDown := by
  have hBridge1 : q11EdgeS001G020082P03AtanRatio = N3.frac (44307924737500000000) (741553506833564357093) := rfl
  have hInt2 : 0 < (741553506833564357093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65695972040 : Int) * 741553506833564357093 ≤ (44307924737500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403329571677696320280 rfl
  have hInt4 : (44307924737500000000 : Int) * 1099511627776 < ((65695972040 : Int)+1) * 741553506833564357093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338223935155868036812 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P03AtanRatio) = N3.frac (65695972040) 1099511627776 := root129_rdn_cert (65695972040 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65695972040 : Int) * 137438953472 = (8211996505 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P03AtanRatio) = q11EdgeS001G020082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P03AtanUp_exact : rup q11EdgeS001G020082P03AtanRatio = q11EdgeS001G020082P03AtanUp := by
  have hBridge1 : q11EdgeS001G020082P03AtanRatio = N3.frac (44307924737500000000) (741553506833564357093) := rfl
  have hInt2 : 0 < (741553506833564357093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65695972041 : Int)-1) * 741553506833564357093 < (44307924737500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403329571677696320279 rfl
  have hInt4 : (44307924737500000000 : Int) * 1099511627776 ≤ (65695972041 : Int) * 741553506833564357093 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338223935155868036813 rfl
  have hBridge5 : (rup q11EdgeS001G020082P03AtanRatio) = N3.frac (65695972041) 1099511627776 := root129_rup_cert (65695972041 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P03AtanUp = N3.frac (65695972041) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65695972041 : Int) * 1099511627776 = (65695972041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P03AtanRatio) = q11EdgeS001G020082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P03AtanH0 : Rat := ((1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057 : Rat) / (693 * 2 ^ 370))
def q11EdgeS001G020082P03AtanH1 : Rat := ((29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631 : Rat) / (693 * 2 ^ 296))
def q11EdgeS001G020082P03AtanH2 : Rat := ((4658932905444232726400340412290135683480105148162197366540974296611797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G020082P03AtanH3 : Rat := ((35226580700256101136444718839641657126454689119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G020082P03AtanH4 : Rat := ((207177193266881199467399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G020082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P03AtanP1 : Rat := ((67436886598132215025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G020082P03AtanP2 : Rat := ((4547733674049344352898970950712835750625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G020082P03AtanP3 : Rat := ((306685000055372809304107372468969898044621103970339778140625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G020082P03AtanP4 : Rat := ((20681881570082348226603214290172133077164404499119588204374773494869107187890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G020082P03AtanP5 : Rat := ((1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G020082P03AtanP6 : Rat := ((94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G020082P03AtanH6_exact : hsum (-q11EdgeS001G020082P03AtanDown ^ 2) 6 0 = q11EdgeS001G020082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge8 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (-67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P03AtanH5_exact : hsum (-q11EdgeS001G020082P03AtanDown ^ 2) 5 1 = q11EdgeS001G020082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge8 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (-67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-67436886598132215025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH6)) = q11EdgeS001G020082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P03AtanDown ^ 2) 5 0 q11EdgeS001G020082P03AtanH6 q11EdgeS001G020082P03AtanH5 q11EdgeS001G020082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e74b1dff71b0f72 : q11EdgeS001G020082P03AtanH4 = N3.frac (207177193266881199467399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanH4_exact : hsum (-q11EdgeS001G020082P03AtanDown ^ 2) 4 2 = q11EdgeS001G020082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge8 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (-67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P03AtanH4 = N3.frac (207177193266881199467399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e74b1dff71b0f72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-67436886598132215025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-67436886598132215025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH5) = N3.frac (-67436886598132215025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-67436886598132215025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207177193266881199467399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH5)) = N3.frac (207177193266881199467399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207177193266881199467399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207177193266881199467399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH5)) = q11EdgeS001G020082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P03AtanDown ^ 2) 4 1 q11EdgeS001G020082P03AtanH5 q11EdgeS001G020082P03AtanH4 q11EdgeS001G020082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_922450606ebde071 : q11EdgeS001G020082P03AtanH3 = N3.frac (35226580700256101136444718839641657126454689119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanH3_exact : hsum (-q11EdgeS001G020082P03AtanDown ^ 2) 3 3 = q11EdgeS001G020082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge8 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (-67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P03AtanH3 = N3.frac (35226580700256101136444718839641657126454689119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_922450606ebde071
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P03AtanH4 = N3.frac (207177193266881199467399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e74b1dff71b0f72
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-67436886598132215025 : Int) * (207177193266881199467399 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-13971384888057988535408414890478214145469975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH4) = N3.frac (-13971384888057988535408414890478214145469975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-13971384888057988535408414890478214145469975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35226580700256101136444718839641657126454689119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH4)) = N3.frac (35226580700256101136444718839641657126454689119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35226580700256101136444718839641657126454689119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35226580700256101136444718839641657126454689119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH4)) = q11EdgeS001G020082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P03AtanDown ^ 2) 3 2 q11EdgeS001G020082P03AtanH4 q11EdgeS001G020082P03AtanH3 q11EdgeS001G020082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e14d09d48dc9bd33 : q11EdgeS001G020082P03AtanH2 = N3.frac (4658932905444232726400340412290135683480105148162197366540974296611797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanH2_exact : hsum (-q11EdgeS001G020082P03AtanDown ^ 2) 2 4 = q11EdgeS001G020082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge8 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (-67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P03AtanH2 = N3.frac (4658932905444232726400340412290135683480105148162197366540974296611797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e14d09d48dc9bd33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P03AtanH3 = N3.frac (35226580700256101136444718839641657126454689119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_922450606ebde071
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-67436886598132215025 : Int) * (35226580700256101136444718839641657126454689119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2375570927923123605143990307203066145506024608591363162045235812975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH3) = N3.frac (-2375570927923123605143990307203066145506024608591363162045235812975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2375570927923123605143990307203066145506024608591363162045235812975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4658932905444232726400340412290135683480105148162197366540974296611797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH3)) = N3.frac (4658932905444232726400340412290135683480105148162197366540974296611797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4658932905444232726400340412290135683480105148162197366540974296611797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4658932905444232726400340412290135683480105148162197366540974296611797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH3)) = q11EdgeS001G020082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P03AtanDown ^ 2) 2 3 q11EdgeS001G020082P03AtanH3 q11EdgeS001G020082P03AtanH2 q11EdgeS001G020082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51e0f1ac28e3b2a0 : q11EdgeS001G020082P03AtanH1 = N3.frac (29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanH1_exact : hsum (-q11EdgeS001G020082P03AtanDown ^ 2) 1 5 = q11EdgeS001G020082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge8 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (-67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P03AtanH1 = N3.frac (29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_51e0f1ac28e3b2a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P03AtanH2 = N3.frac (4658932905444232726400340412290135683480105148162197366540974296611797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e14d09d48dc9bd33
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-67436886598132215025 : Int) * (4658932905444232726400340412290135683480105148162197366540974296611797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-62836786002549872022789349799646656945700104692474961221416963357982943799629498431129985 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH2) = N3.frac (-62836786002549872022789349799646656945700104692474961221416963357982943799629498431129985) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-62836786002549872022789349799646656945700104692474961221416963357982943799629498431129985 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH2)) = N3.frac (29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH2)) = q11EdgeS001G020082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P03AtanDown ^ 2) 1 4 q11EdgeS001G020082P03AtanH2 q11EdgeS001G020082P03AtanH1 q11EdgeS001G020082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f765805626af8225 : q11EdgeS001G020082P03AtanH0 = N3.frac (1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanH0_exact : hsum (-q11EdgeS001G020082P03AtanDown ^ 2) 0 6 = q11EdgeS001G020082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge8 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (-67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P03AtanH0 = N3.frac (1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f765805626af8225
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P03AtanH1 = N3.frac (29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_51e0f1ac28e3b2a0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-67436886598132215025 : Int) * (29346870122326592998477895276610750543234874828859479657337860774195897071533544197091669631 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-1979061552449452937124949773929977606057741622210863949885550742425743112145594743858502120650584585365554405775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH1) = N3.frac (-1979061552449452937124949773929977606057741622210863949885550742425743112145594743858502120650584585365554405775) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-1979061552449452937124949773929977606057741622210863949885550742425743112145594743858502120650584585365554405775 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH1)) = N3.frac (1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P03AtanDown ^ 2)) * q11EdgeS001G020082P03AtanH1)) = q11EdgeS001G020082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P03AtanDown ^ 2) 0 5 q11EdgeS001G020082P03AtanH1 q11EdgeS001G020082P03AtanH0 q11EdgeS001G020082P03AtanH1_exact hBridge33
theorem q11EdgeS001G020082P03AtanP0_exact : (q11EdgeS001G020082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67c617e8fa7c414d : q11EdgeS001G020082P03AtanP1 = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanP1_exact : (q11EdgeS001G020082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P03AtanP1 = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_67c617e8fa7c414d
  have hBridge2 : q11EdgeS001G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge10 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (67436886598132215025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P03AtanP0 * (q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67436886598132215025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (67436886598132215025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P03AtanP0 * (q11EdgeS001G020082P03AtanDown ^ 2)) = q11EdgeS001G020082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03AtanDown ^ 2) 0 q11EdgeS001G020082P03AtanP0 q11EdgeS001G020082P03AtanP1 q11EdgeS001G020082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee5f11be68b59ac9 : q11EdgeS001G020082P03AtanP2 = N3.frac (4547733674049344352898970950712835750625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanP2_exact : (q11EdgeS001G020082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P03AtanP2 = N3.frac (4547733674049344352898970950712835750625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ee5f11be68b59ac9
  have hBridge2 : q11EdgeS001G020082P03AtanP1 = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_67c617e8fa7c414d
  have hBridge3 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge10 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67436886598132215025 : Int) * (67436886598132215025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4547733674049344352898970950712835750625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P03AtanP1 * (q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (4547733674049344352898970950712835750625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4547733674049344352898970950712835750625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4547733674049344352898970950712835750625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P03AtanP1 * (q11EdgeS001G020082P03AtanDown ^ 2)) = q11EdgeS001G020082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03AtanDown ^ 2) 1 q11EdgeS001G020082P03AtanP1 q11EdgeS001G020082P03AtanP2 q11EdgeS001G020082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_08e753c7a86acfd1 : q11EdgeS001G020082P03AtanP3 = N3.frac (306685000055372809304107372468969898044621103970339778140625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanP3_exact : (q11EdgeS001G020082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P03AtanP3 = N3.frac (306685000055372809304107372468969898044621103970339778140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_08e753c7a86acfd1
  have hBridge2 : q11EdgeS001G020082P03AtanP2 = N3.frac (4547733674049344352898970950712835750625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ee5f11be68b59ac9
  have hBridge3 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge10 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4547733674049344352898970950712835750625 : Int) * (67436886598132215025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (306685000055372809304107372468969898044621103970339778140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P03AtanP2 * (q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (306685000055372809304107372468969898044621103970339778140625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306685000055372809304107372468969898044621103970339778140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (306685000055372809304107372468969898044621103970339778140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P03AtanP2 * (q11EdgeS001G020082P03AtanDown ^ 2)) = q11EdgeS001G020082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03AtanDown ^ 2) 2 q11EdgeS001G020082P03AtanP2 q11EdgeS001G020082P03AtanP3 q11EdgeS001G020082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f22ac6d2c507dd70 : q11EdgeS001G020082P03AtanP4 = N3.frac (20681881570082348226603214290172133077164404499119588204374773494869107187890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanP4_exact : (q11EdgeS001G020082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P03AtanP4 = N3.frac (20681881570082348226603214290172133077164404499119588204374773494869107187890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f22ac6d2c507dd70
  have hBridge2 : q11EdgeS001G020082P03AtanP3 = N3.frac (306685000055372809304107372468969898044621103970339778140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_08e753c7a86acfd1
  have hBridge3 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge10 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306685000055372809304107372468969898044621103970339778140625 : Int) * (67436886598132215025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (20681881570082348226603214290172133077164404499119588204374773494869107187890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P03AtanP3 * (q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (20681881570082348226603214290172133077164404499119588204374773494869107187890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20681881570082348226603214290172133077164404499119588204374773494869107187890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (20681881570082348226603214290172133077164404499119588204374773494869107187890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P03AtanP3 * (q11EdgeS001G020082P03AtanDown ^ 2)) = q11EdgeS001G020082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03AtanDown ^ 2) 3 q11EdgeS001G020082P03AtanP3 q11EdgeS001G020082P03AtanP4 q11EdgeS001G020082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f5c266caf173084f : q11EdgeS001G020082P03AtanP5 = N3.frac (1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanP5_exact : (q11EdgeS001G020082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P03AtanP5 = N3.frac (1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f5c266caf173084f
  have hBridge2 : q11EdgeS001G020082P03AtanP4 = N3.frac (20681881570082348226603214290172133077164404499119588204374773494869107187890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f22ac6d2c507dd70
  have hBridge3 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge10 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20681881570082348226603214290172133077164404499119588204374773494869107187890625 : Int) * (67436886598132215025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P03AtanP4 * (q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P03AtanP4 * (q11EdgeS001G020082P03AtanDown ^ 2)) = q11EdgeS001G020082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03AtanDown ^ 2) 4 q11EdgeS001G020082P03AtanP4 q11EdgeS001G020082P03AtanP5 q11EdgeS001G020082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e73e315cee2ffa1 : q11EdgeS001G020082P03AtanP6 = N3.frac (94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanP6_exact : (q11EdgeS001G020082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P03AtanP6 = N3.frac (94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8e73e315cee2ffa1
  have hBridge2 : q11EdgeS001G020082P03AtanP5 = N3.frac (1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f5c266caf173084f
  have hBridge3 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8211996505 : Int) * (8211996505 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (67436886598132215025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P03AtanDown ^ 2) = (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanDown) := pow_two q11EdgeS001G020082P03AtanDown
  have hBridge10 : (q11EdgeS001G020082P03AtanDown ^ 2) = N3.frac (67436886598132215025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1394721702077643962367822845751470253866956195438429279248841256497855232070280213330918388681640625 : Int) * (67436886598132215025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P03AtanP5 * (q11EdgeS001G020082P03AtanDown ^ 2)) = N3.frac (94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P03AtanP5 * (q11EdgeS001G020082P03AtanDown ^ 2)) = q11EdgeS001G020082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P03AtanDown ^ 2) 5 q11EdgeS001G020082P03AtanP5 q11EdgeS001G020082P03AtanP6 q11EdgeS001G020082P03AtanP5_exact hBridge19
def q11EdgeS001G020082P03AtanSeries : QI := ⟨((3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Rat) / (9009 * 2 ^ 481)), ((3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G020082P03AtanShifted : QI := ⟨((3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Rat) / (9009 * 2 ^ 481)), ((3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G020082P03AtanPositive : QI := ⟨((8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G020082P03AtanValue : QI := ⟨((415372716759 : Rat) / 274877906944), ((830745433519 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3b799b13f04e9db0 : q11EdgeS001G020082P03AtanSeries.lo = N3.frac (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_443f7bcdbd5ed53c : q11EdgeS001G020082P03AtanSeries.hi = N3.frac (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanSeries_exact : atser q11EdgeS001G020082P03AtanRatio = q11EdgeS001G020082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P03AtanRatio q11EdgeS001G020082P03AtanDown q11EdgeS001G020082P03AtanUp q11EdgeS001G020082P03AtanH0 q11EdgeS001G020082P03AtanP6 q11EdgeS001G020082P03AtanSeries
    q11EdgeS001G020082P03AtanDown_exact q11EdgeS001G020082P03AtanUp_exact q11EdgeS001G020082P03AtanH0_exact q11EdgeS001G020082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P03AtanDown = N3.frac (8211996505) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G020082P03AtanUp = N3.frac (65695972041) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P03AtanH0 = N3.frac (1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f765805626af8225
  have hBridge7 : q11EdgeS001G020082P03AtanP6 = N3.frac (94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8e73e315cee2ffa1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8211996505 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8211996505 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (8211996505 : Int) * (1664621908546511368236542945086880835804602616924697982539870755967918811797984224208173145501129599684592526483057 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (13669869295130380985901258678335872344978875553099473680797969671160257174608799215242654263290132746161922929827984025715785 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanH0) = N3.frac (13669869295130380985901258678335872344978875553099473680797969671160257174608799215242654263290132746161922929827984025715785) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8211996505 : Int) * (94055689258964020045926487061521106358542797714616656156000779250466311443293354854434944124879238260747346582275390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (772384991469978572537898251236139045400086731725353967767865133982105869192566535754344544903378588144319488821669202760009765625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanP6) = N3.frac (772384991469978572537898251236139045400086731725353967767865133982105869192566535754344544903378588144319488821669202760009765625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (772384991469978572537898251236139045400086731725353967767865133982105869192566535754344544903378588144319488821669202760009765625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (772384991469978572537898251236139045400086731725353967767865133982105869192566535754344544903378588144319488821669202760009765625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanP6) / (13 : Rat)) = N3.frac (772384991469978572537898251236139045400086731725353967767865133982105869192566535754344544903378588144319488821669202760009765625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((13669869295130380985901258678335872344978875553099473680797969671160257174608799215242654263290132746161922929827984025715785 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (772384991469978572537898251236139045400086731725353967767865133982105869192566535754344544903378588144319488821669202760009765625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanH0) - ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanP6) / (13 : Rat))) = N3.frac (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((13669869295130380985901258678335872344978875553099473680797969671160257174608799215242654263290132746161922929827984025715785 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (772384991469978572537898251236139045400086731725353967767865133982105869192566535754344544903378588144319488821669202760009765625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3356814894395696431650453004355399563828547477982489084681274096267466468164826435510016969606313094393910958327058918111015567006665619382407928845 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanH0) + ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanP6) / (13 : Rat))) = N3.frac (3356814894395696431650453004355399563828547477982489084681274096267466468164826435510016969606313094393910958327058918111015567006665619382407928845) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65695972041 : Int) * 137438953472 - (8211996505 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G020082P03AtanUp - q11EdgeS001G020082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3356814894395696431650453004355399563828547477982489084681274096267466468164826435510016969606313094393910958327058918111015567006665619382407928845 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanH0) + ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P03AtanUp - q11EdgeS001G020082P03AtanDown)) = N3.frac (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P03AtanSeries.lo = N3.frac (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b799b13f04e9db0
  have hBridge52 : q11EdgeS001G020082P03AtanSeries.hi = N3.frac (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_443f7bcdbd5ed53c
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanH0) - ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanP6) / (13 : Rat))) = q11EdgeS001G020082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanH0) + ((q11EdgeS001G020082P03AtanDown * q11EdgeS001G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P03AtanUp - q11EdgeS001G020082P03AtanDown)) = q11EdgeS001G020082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8b1fba41c20bc88 : q11EdgeS001G020082P03AtanShifted.lo = N3.frac (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b3c43ffbf29c34a : q11EdgeS001G020082P03AtanShifted.hi = N3.frac (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanShifted_exact : atanS q11EdgeS001G020082P03AtanReduced = q11EdgeS001G020082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P03AtanReduced q11EdgeS001G020082P03AtanRatio q11EdgeS001G020082P03AtanIndex q11EdgeS001G020082P03AtanSeries q11EdgeS001G020082P03AtanShifted
    q11EdgeS001G020082P03AtanIndex_exact q11EdgeS001G020082P03AtanRatio_exact q11EdgeS001G020082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P03AtanSeries.lo = N3.frac (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b799b13f04e9db0
  have hBridge5 : q11EdgeS001G020082P03AtanSeries.hi = N3.frac (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_443f7bcdbd5ed53c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P03AtanSeries.lo) = N3.frac (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P03AtanSeries.hi) = N3.frac (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P03AtanShifted.lo = N3.frac (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b8b1fba41c20bc88
  have hBridge17 : q11EdgeS001G020082P03AtanShifted.hi = N3.frac (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b3c43ffbf29c34a
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P03AtanSeries.lo) = q11EdgeS001G020082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P03AtanSeries.hi) = q11EdgeS001G020082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f976474e44b2d518 : q11EdgeS001G020082P03AtanPositive.lo = N3.frac (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83b28c124556ccd5 : q11EdgeS001G020082P03AtanPositive.hi = N3.frac (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P03AtanPositive_exact : atanP q11EdgeS001G020082P03AtanMagnitude = q11EdgeS001G020082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P03AtanMagnitude q11EdgeS001G020082P03AtanReduced q11EdgeS001G020082P03AtanShifted q11EdgeS001G020082P03AtanPositive
    q11EdgeS001G020082P03AtanReduced_exact q11EdgeS001G020082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P03AtanMagnitude = N3.frac (741553506833564357093) (44307924737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44307924737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44307924737499999999 rfl
  have hInt7 : (1 : Int) * 44307924737500000000 < (741553506833564357093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697245582096064357092 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P03AtanShifted.lo = N3.frac (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b8b1fba41c20bc88
  have hBridge24 : q11EdgeS001G020082P03AtanShifted.hi = N3.frac (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b3c43ffbf29c34a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (3356814894446853385300289898706640643400914922123051233262774474432122290074345024155435734381669775455475770531253524026256598233253222711096908813 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P03AtanShifted.hi) = N3.frac (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (3356814894395695361124854826965098026301571264693772160161063924926867141903750736311282268709094538872371722244335750084204060173150594008872772595 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P03AtanShifted.lo) = N3.frac (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P03AtanPositive.lo = N3.frac (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f976474e44b2d518
  have hBridge46 : q11EdgeS001G020082P03AtanPositive.hi = N3.frac (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_83b28c124556ccd5
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P03AtanShifted.hi) = q11EdgeS001G020082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P03AtanShifted.lo) = q11EdgeS001G020082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P03AtanValue_exact : atanI q11EdgeS001G020082P03AtanArgument = q11EdgeS001G020082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P03AtanArgument q11EdgeS001G020082P03AtanMagnitude q11EdgeS001G020082P03AtanPositive q11EdgeS001G020082P03AtanValue
    q11EdgeS001G020082P03AtanMagnitude_exact q11EdgeS001G020082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P03AtanArgument = N3.frac (741553506833564357093) (44307924737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44307924737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44307924737499999999 rfl
  have hInt7 : (0 : Int) * 44307924737500000000 ≤ (741553506833564357093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741553506833564357093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P03AtanPositive.lo = N3.frac (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f976474e44b2d518
  have hBridge10 : q11EdgeS001G020082P03AtanPositive.hi = N3.frac (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_83b28c124556ccd5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1661490867036 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2013259620284221077266120941710571066632184575471976736344336783969578159494842497636660761116125485612955101309397297296337401039073995018304057393967892858404864 rfl
  have hInt13 : (8105927588902203204683904708020725539283646275211831895065314010879622542625093974710181429162235475767257079717713412031258560372397973912566516051716415729419139 : Int) * 1099511627776 < ((1661490867036 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3350935762748916055858575683656905444081224975627557317093877527489958201251020171671779958965012966569601207908580658648694873759263590874252742606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P03AtanPositive.lo) = N3.frac (1661490867036) 1099511627776 := root129_rdn_cert (1661490867036 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1661490867038 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2013371902519160509323745550048058027894989122362094991510335385777921330974155642246558233514858348844778516769925693547511205369112259240185563411404597911093247 rfl
  have hInt17 : (8105927588907082014084145930272570933153476573813110717543284301652818038149643052539237521007065790527440645344993434235070334271936982182722903795375156881538173 : Int) * 1099511627776 ≤ (1661490867038 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3350823480513976623800951075319418482818420428737439061927878925681615029771707027061882486566280103337777792448052262397521069429225326652371236588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G020082P03AtanPositive.hi) = N3.frac (1661490867038) 1099511627776 := root129_rup_cert (1661490867038 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P03AtanValue.lo = N3.frac (415372716759) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G020082P03AtanValue.hi = N3.frac (830745433519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661490867036 : Int) * 274877906944 = (415372716759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P03AtanPositive.lo) = q11EdgeS001G020082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661490867038 : Int) * 549755813888 = (830745433519 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P03AtanPositive.hi) = q11EdgeS001G020082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P03 : EV := ⟨⟨((-81429667809 : Rat) / 137438953472), ((-651437342467 : Rat) / 1099511627776)⟩, ⟨((633416152009 : Rat) / 1099511627776), ((1266832304023 : Rat) / 2199023255552)⟩, ⟨((415372716759 : Rat) / 274877906944), ((830745433519 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G020082P03AtU_exact : edge q11EdgeS001G020082P03U q11EdgeS001G020082Y = q11EdgeS001G020082P03 := by
  refine q11Edge082_exact q11EdgeS001G020082P03U q11EdgeS001G020082Y q11EdgeS001G020082P03LogArgument q11EdgeS001G020082P03AtanArgument q11EdgeS001G020082P03LogValue q11EdgeS001G020082P03AtanValue q11EdgeS001G020082P03
    q11EdgeS001G020082P03LogArgument_exact q11EdgeS001G020082P03AtanArgument_exact q11EdgeS001G020082P03LogValue_exact q11EdgeS001G020082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P03U = N3.frac (2224660520500693071279) (1252695406990850011250) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (1252695406990850011250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252695406990850011249 rfl
  have hInt18 : (0 : Int) * 1252695406990850011250 ≤ (2224660520500693071279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224660520500693071279 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P03LogValue.lo = N3.frac (633416152009) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G020082P03LogValue.hi = N3.frac (1266832304023) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633416152009 : Int) * (1099511627776 : Int) = (633416152009 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.lo) = N3.frac (633416152009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1266832304023 : Int) * (2199023255552 : Int) = (1266832304023 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.hi) = N3.frac (1266832304023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P03AtanValue.lo = N3.frac (415372716759) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G020082P03AtanValue.hi = N3.frac (830745433519) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633416152009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466095475767 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.lo) - (1 : Rat)) = N3.frac (-466095475767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252695406990850011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377353166048028305807355412480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2224660520500693071279 : Int) * (-466095475767 : Int) * (1377353166048028305807355412480000 : Int) = (-1036904203722832394111025948195993 : Int) * 1252695406990850011250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1036904203722832394111025948195993) (1377353166048028305807355412480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (415372716759 : Int) * (2152114321950044227823992832 : Int) = (345080682603162692358046875 : Int) * 1002156325592680009 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P03AtanValue.lo) = N3.frac (345080682603162692358046875) (2152114321950044227823992832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377353166048028305807355412480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377353166048028305807355412480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1036904203722832394111025948195993 : Int) * 2152114321950044227823992832 + (345080682603162692358046875 : Int) * 1377353166048028305807355412480000) * (1377353166048028305807355412480000 : Int) = (-816052566856808271001875948195993 : Int) * 1377353166048028305807355412480000 * 2152114321950044227823992832 := rfl
  have hBridge57 : ((q11EdgeS001G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P03AtanValue.lo)) = N3.frac (-816052566856808271001875948195993) (1377353166048028305807355412480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1266832304023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-932190951529 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.hi) - (1 : Rat)) = N3.frac (-932190951529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252695406990850011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2224660520500693071279 : Int) * (-932190951529 : Int) * (2754706332096056611614710824960000 : Int) = (-2073808407434541485619548431035591 : Int) * 1252695406990850011250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2073808407434541485619548431035591) (2754706332096056611614710824960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (830745433519 : Int) * (4304228643900088455647985664 : Int) = (690161365207156158304921875 : Int) * 1002156325592680009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P03AtanValue.hi) = N3.frac (690161365207156158304921875) (4304228643900088455647985664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754706332096056611614710824960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2073808407434541485619548431035591 : Int) * 4304228643900088455647985664 + (690161365207156158304921875 : Int) * 2754706332096056611614710824960000) * (2754706332096056611614710824960000 : Int) = (-1632105133701961544304398431035591 : Int) * 2754706332096056611614710824960000 * 4304228643900088455647985664 := rfl
  have hBridge77 : ((q11EdgeS001G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P03AtanValue.hi)) = N3.frac (-1632105133701961544304398431035591) (2754706332096056611614710824960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377353166048028305807355412480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-651437342472 : Int) * 1377353166048028305807355412480000 ≤ (-816052566856808271001875948195993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210568293363372145756868739858432 rfl
  have hInt80 : (-816052566856808271001875948195993 : Int) * 1099511627776 < ((-651437342472 : Int)+1) * 1377353166048028305807355412480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1166784872684656160050486672621567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P03AtanValue.lo))) = N3.frac (-651437342472) 1099511627776 := root129_rdn_cert (-651437342472 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754706332096056611614710824960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-651437342467 : Int)-1) * 2754706332096056611614710824960000 < (-1632105133701961544304398431035591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217116750484181601851184601104383 rfl
  have hInt84 : (-1632105133701961544304398431035591 : Int) * 1099511627776 ≤ (-651437342467 : Int) * 2754706332096056611614710824960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 537589581611875009763526223855616 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P03AtanValue.hi))) = N3.frac (-651437342467) 1099511627776 := root129_rup_cert (-651437342467 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P03.g.lo = N3.frac (-81429667809) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-651437342472 : Int) * 137438953472 = (-81429667809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P03AtanValue.lo))) = q11EdgeS001G020082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P03.g.hi = N3.frac (-651437342467) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-651437342467 : Int) * 1099511627776 = (-651437342467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P03AtanValue.hi))) = q11EdgeS001G020082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P03.l.lo = N3.frac (633416152009) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633416152009 : Int) * 1099511627776 = (633416152009 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.lo) = q11EdgeS001G020082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P03.l.hi = N3.frac (1266832304023) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1266832304023 : Int) * 2199023255552 = (1266832304023 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P03LogValue.hi) = q11EdgeS001G020082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P03.a.lo = N3.frac (415372716759) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (415372716759 : Int) * 274877906944 = (415372716759 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G020082P03AtanValue.lo = q11EdgeS001G020082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P03.a.hi = N3.frac (830745433519) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (830745433519 : Int) * 549755813888 = (830745433519 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G020082P03AtanValue.hi = q11EdgeS001G020082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P03_exact : edge (q11EdgeS001G020082X - pinnedEdge 3) q11EdgeS001G020082Y = q11EdgeS001G020082P03 := by
  rw [q11EdgeS001G020082P03U_exact]
  exact q11EdgeS001G020082P03AtU_exact

end Li2Lean.P0.Q11Data
end
