/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G016.Coordinates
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
def q11EdgeS004G016082P07U : Rat := ((21266283602402639 : Rat) / 21562885464305000)
def q11EdgeS004G016082P07LogArgument : Rat := ((701252659330694158736961130414321 : Rat) / 464958029546735855429133025000000)
def q11EdgeS004G016082P07AtanArgument : Rat := ((21266283602402639 : Rat) / 15779665429687500)
theorem q11EdgeS004G016082P07U_exact : q11EdgeS004G016082X - pinnedEdge 7 = q11EdgeS004G016082P07U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (36 : Int) * 5390721366076250) * (21562885464305000 : Int) = (21266283602402639 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 7) = N3.frac (21266283602402639) (21562885464305000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P07U = N3.frac (21266283602402639) (21562885464305000) := rfl
  have hInt9 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21266283602402639 : Int) * 21562885464305000 = (21266283602402639 : Int) * 21562885464305000 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 7) = q11EdgeS004G016082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P07LogArgument_exact : q11EdgeS004G016082P07U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P07LogArgument := by
  have hBridge1 : q11EdgeS004G016082P07U = N3.frac (21266283602402639) (21562885464305000) := rfl
  have hInt2 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21266283602402639 : Int) * (21266283602402639 : Int) * (464958029546735855429133025000000 : Int) = (452254818257819364730613474164321 : Int) * 21562885464305000 * 21562885464305000 := rfl
  have hBridge6 : (q11EdgeS004G016082P07U * q11EdgeS004G016082P07U) = N3.frac (452254818257819364730613474164321) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07U ^ 2) = (q11EdgeS004G016082P07U * q11EdgeS004G016082P07U) := pow_two q11EdgeS004G016082P07U
  have hBridge8 : (q11EdgeS004G016082P07U ^ 2) = N3.frac (452254818257819364730613474164321) (464958029546735855429133025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((452254818257819364730613474164321 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 464958029546735855429133025000000) * (464958029546735855429133025000000 : Int) = (701252659330694158736961130414321 : Int) * 464958029546735855429133025000000 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P07U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (701252659330694158736961130414321) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P07LogArgument = N3.frac (701252659330694158736961130414321) (464958029546735855429133025000000) := rfl
  have hInt23 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (701252659330694158736961130414321 : Int) * 464958029546735855429133025000000 = (701252659330694158736961130414321 : Int) * 464958029546735855429133025000000 := rfl
  have hBridge26 : ((q11EdgeS004G016082P07U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P07AtanArgument_exact : q11EdgeS004G016082P07U / q11EdgeS004G016082Y = q11EdgeS004G016082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P07U = N3.frac (21266283602402639) (21562885464305000) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21266283602402639 : Int) * 8625154185722 * (15779665429687500 : Int) = (21266283602402639 : Int) * 21562885464305000 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P07U / q11EdgeS004G016082Y) = N3.frac (21266283602402639) (15779665429687500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P07AtanArgument = N3.frac (21266283602402639) (15779665429687500) := rfl
  have hInt10 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21266283602402639 : Int) * 15779665429687500 = (21266283602402639 : Int) * 15779665429687500 := rfl
  have hBridge13 : (q11EdgeS004G016082P07U / q11EdgeS004G016082Y) = q11EdgeS004G016082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P07LogK : Int := 1
def q11EdgeS004G016082P07LogDown : Rat := ((829145217359 : Rat) / 1099511627776)
def q11EdgeS004G016082P07LogUp : Rat := ((51821576085 : Rat) / 68719476736)
def q11EdgeS004G016082P07LogY : Rat := ((-270366410417 : Rat) / 1928656845135)
theorem q11EdgeS004G016082P07LogK_exact : logRed q11EdgeS004G016082P07LogArgument = q11EdgeS004G016082P07LogK := by
  have hBridge1 : q11EdgeS004G016082P07LogArgument = N3.frac (701252659330694158736961130414321) (464958029546735855429133025000000) := rfl
  have hInt2 : (464958029546735855429133025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-149617658703419853313146223359919 : Int) * 701252659330694158736961130414321 + (225654305079721616738285837740247 : Int) * 464958029546735855429133025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P07LogArgument.num = (701252659330694158736961130414321 : Int) ∧ q11EdgeS004G016082P07LogArgument.den = (464958029546735855429133025000000 : Nat) := N3.canonical hInt2 (-149617658703419853313146223359919) (225654305079721616738285837740247) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 701252659330694158736961130414321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (701252659330694158736961130414321 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 701252659330694158736961130414321 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 464958029546735855429133025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (464958029546735855429133025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 464958029546735855429133025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (701252659330694158736961130414321 : Int) * 1 * (929916059093471710858266050000000 : Int) = (701252659330694158736961130414321 : Int) * 464958029546735855429133025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P07LogArgument / pow2z (1 : Int)) = N3.frac (701252659330694158736961130414321) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (929916059093471710858266050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929916059093471710858266049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (701252659330694158736961130414321 : Int) * 3 ≤ (4 : Int) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1615906258381804367222180808757037 rfl
  have hBridge42 : (q11EdgeS004G016082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (929916059093471710858266050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929916059093471710858266049999999 rfl
  have hInt45 : (2 : Int) * 929916059093471710858266050000000 ≤ (701252659330694158736961130414321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243925859805139054494351291242963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 701252659330694158736961130414321 : Int) - (Nat.log2 464958029546735855429133025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G016082P07LogDown_exact : rdn (q11EdgeS004G016082P07LogArgument / pow2z q11EdgeS004G016082P07LogK) = q11EdgeS004G016082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogArgument = N3.frac (701252659330694158736961130414321) (464958029546735855429133025000000) := rfl
  have hInt10 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (701252659330694158736961130414321 : Int) * 1 * (929916059093471710858266050000000 : Int) = (701252659330694158736961130414321 : Int) * 464958029546735855429133025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P07LogArgument / pow2z q11EdgeS004G016082P07LogK) = N3.frac (701252659330694158736961130414321) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (929916059093471710858266050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (829145217359 : Int) * 929916059093471710858266050000000 ≤ (701252659330694158736961130414321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259038955396460248390742061780096 rfl
  have hInt18 : (701252659330694158736961130414321 : Int) * 1099511627776 < ((829145217359 : Int)+1) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670877103697011462467523988219903 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P07LogArgument / pow2z q11EdgeS004G016082P07LogK)) = N3.frac (829145217359) 1099511627776 := root129_rdn_cert (829145217359 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P07LogDown = N3.frac (829145217359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (829145217359 : Int) * 1099511627776 = (829145217359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P07LogArgument / pow2z q11EdgeS004G016082P07LogK)) = q11EdgeS004G016082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P07LogUp_exact : rup (q11EdgeS004G016082P07LogArgument / pow2z q11EdgeS004G016082P07LogK) = q11EdgeS004G016082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogArgument = N3.frac (701252659330694158736961130414321) (464958029546735855429133025000000) := rfl
  have hInt10 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (701252659330694158736961130414321 : Int) * 1 * (929916059093471710858266050000000 : Int) = (701252659330694158736961130414321 : Int) * 464958029546735855429133025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P07LogArgument / pow2z q11EdgeS004G016082P07LogK) = N3.frac (701252659330694158736961130414321) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (929916059093471710858266050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((829145217360 : Int)-1) * 929916059093471710858266050000000 < (701252659330694158736961130414321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259038955396460248390742061780095 rfl
  have hInt18 : (701252659330694158736961130414321 : Int) * 1099511627776 ≤ (829145217360 : Int) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670877103697011462467523988219904 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P07LogArgument / pow2z q11EdgeS004G016082P07LogK)) = N3.frac (829145217360) 1099511627776 := root129_rup_cert (829145217360 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P07LogUp = N3.frac (51821576085) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (829145217360 : Int) * 68719476736 = (51821576085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P07LogArgument / pow2z q11EdgeS004G016082P07LogK)) = q11EdgeS004G016082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P07LogY_exact : logCoordinate q11EdgeS004G016082P07LogDown = q11EdgeS004G016082P07LogY := by
  have hBridge1 : q11EdgeS004G016082P07LogDown = N3.frac (829145217359) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((829145217359 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-270366410417 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P07LogDown - (1 : Rat)) = N3.frac (-270366410417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((829145217359 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1928656845135 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P07LogDown + (1 : Rat)) = N3.frac (1928656845135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-270366410417 : Int) * 1099511627776 * (1928656845135 : Int) = (-270366410417 : Int) * 1099511627776 * (1928656845135 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P07LogDown - (1 : Rat)) / (q11EdgeS004G016082P07LogDown + (1 : Rat))) = N3.frac (-270366410417) (1928656845135) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P07LogDown = ((q11EdgeS004G016082P07LogDown - (1 : Rat)) / (q11EdgeS004G016082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P07LogDown = N3.frac (-270366410417) (1928656845135) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt23 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-270366410417 : Int) * 1928656845135 = (-270366410417 : Int) * 1928656845135 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P07LogDown = q11EdgeS004G016082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P07LogH0 : Rat := ((55196268884369026096477442900311308959524912444375161463712079084582986377792159921722803111246866531173390498198317337527068 : Rat) / 54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125)
def q11EdgeS004G016082P07LogH1 : Rat := ((4972468946849320678410006749385162523803290903410014581260021711570156183749534586075331580704865487 : Rat) / 14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125)
def q11EdgeS004G016082P07LogH2 : Rat := ((803891727996399309924186424627749705296195442242047356769961709365540855008 : Rat) / 3962967430349172744950049045873379453595334718025205661343958184498807078125)
def q11EdgeS004G016082P07LogH3 : Rat := ((154562950601794457500419519953601722605733303779447 : Rat) / 1065394810751770968241813789247651504003509523098125)
def q11EdgeS004G016082P07LogH4 : Rat := ((4619419050231440919986164 : Rat) / 40916889489147005104850475)
def q11EdgeS004G016082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P07LogP1 : Rat := ((73097995881773686113889 : Rat) / 3719717226286091373168225)
def q11EdgeS004G016082P07LogP2 : Rat := ((5343317001931802774894088627985242662678704321 : Rat) / 13836296243529493094049529730488980571474149650625)
def q11EdgeS004G016082P07LogP3 : Rat := ((390585764202222238448614099534422003569417651090203439442112162414369 : Rat) / 51467109485054191492857779816537395501238113221106567030441015383101390625)
def q11EdgeS004G016082P07LogP4 : Rat := ((28551036583133469219209375891928946597519658761089782205110329789365937682326524559344071041 : Rat) / 191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625)
def q11EdgeS004G016082P07LogP5 : Rat := ((2087023554574260187600514451707623740633020530867810856453490909970520106475632702978764001199495614607564032788449 : Rat) / 712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625)
def q11EdgeS004G016082P07LogP6 : Rat := ((152557239197433951045378059338816663738809202069888630659923429155386206773386558813941858159991970410441765396906417784691393083257668161 : Rat) / 2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625)
theorem q11EdgeS004G016082P07LogH6_exact : hsum (q11EdgeS004G016082P07LogY ^ 2) 6 0 = q11EdgeS004G016082P07LogH6 := by
  have hBridge1 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt2 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge6 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge8 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P07LogH5_exact : hsum (q11EdgeS004G016082P07LogY ^ 2) 5 1 = q11EdgeS004G016082P07LogH5 := by
  have hBridge1 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt2 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge6 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge8 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73097995881773686113889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3719717226286091373168225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH6)) = q11EdgeS004G016082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 5 0 q11EdgeS004G016082P07LogH6 q11EdgeS004G016082P07LogH5 q11EdgeS004G016082P07LogH6_exact hBridge32
theorem q11EdgeS004G016082P07LogH4_exact : hsum (q11EdgeS004G016082P07LogY ^ 2) 4 2 = q11EdgeS004G016082P07LogH4 := by
  have hBridge1 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt2 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge6 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge8 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogH4 = N3.frac (4619419050231440919986164) (40916889489147005104850475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40916889489147005104850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73097995881773686113889 : Int) * (1 : Int) * (40916889489147005104850475 : Int) = (73097995881773686113889 : Int) * 3719717226286091373168225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH5) = N3.frac (73097995881773686113889) (40916889489147005104850475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40916889489147005104850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40916889489147005104850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40916889489147005104850475 + (73097995881773686113889 : Int) * 9) * (40916889489147005104850475 : Int) = (4619419050231440919986164 : Int) * 9 * 40916889489147005104850475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH5)) = N3.frac (4619419050231440919986164) (40916889489147005104850475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40916889489147005104850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40916889489147005104850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4619419050231440919986164 : Int) * 40916889489147005104850475 = (4619419050231440919986164 : Int) * 40916889489147005104850475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH5)) = q11EdgeS004G016082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 4 1 q11EdgeS004G016082P07LogH5 q11EdgeS004G016082P07LogH4 q11EdgeS004G016082P07LogH5_exact hBridge32
theorem q11EdgeS004G016082P07LogH3_exact : hsum (q11EdgeS004G016082P07LogY ^ 2) 3 3 = q11EdgeS004G016082P07LogH3 := by
  have hBridge1 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt2 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge6 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge8 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogH3 = N3.frac (154562950601794457500419519953601722605733303779447) (1065394810751770968241813789247651504003509523098125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P07LogH4 = N3.frac (4619419050231440919986164) (40916889489147005104850475) := rfl
  have hInt19 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40916889489147005104850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152199258678824424034544827035378786286215646156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73097995881773686113889 : Int) * (4619419050231440919986164 : Int) * (152199258678824424034544827035378786286215646156875 : Int) = (337670274710004780839241845460419474216808231796 : Int) * 3719717226286091373168225 * 40916889489147005104850475 := rfl
  have hBridge23 : ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH4) = N3.frac (337670274710004780839241845460419474216808231796) (152199258678824424034544827035378786286215646156875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152199258678824424034544827035378786286215646156875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1065394810751770968241813789247651504003509523098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152199258678824424034544827035378786286215646156875 + (337670274710004780839241845460419474216808231796 : Int) * 7) * (1065394810751770968241813789247651504003509523098125 : Int) = (154562950601794457500419519953601722605733303779447 : Int) * 7 * 152199258678824424034544827035378786286215646156875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH4)) = N3.frac (154562950601794457500419519953601722605733303779447) (1065394810751770968241813789247651504003509523098125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1065394810751770968241813789247651504003509523098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1065394810751770968241813789247651504003509523098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154562950601794457500419519953601722605733303779447 : Int) * 1065394810751770968241813789247651504003509523098125 = (154562950601794457500419519953601722605733303779447 : Int) * 1065394810751770968241813789247651504003509523098125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH4)) = q11EdgeS004G016082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 3 2 q11EdgeS004G016082P07LogH4 q11EdgeS004G016082P07LogH3 q11EdgeS004G016082P07LogH4_exact hBridge32
theorem q11EdgeS004G016082P07LogH2_exact : hsum (q11EdgeS004G016082P07LogY ^ 2) 2 4 = q11EdgeS004G016082P07LogH2 := by
  have hBridge1 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt2 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge6 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge8 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogH2 = N3.frac (803891727996399309924186424627749705296195442242047356769961709365540855008) (3962967430349172744950049045873379453595334718025205661343958184498807078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P07LogH3 = N3.frac (154562950601794457500419519953601722605733303779447) (1065394810751770968241813789247651504003509523098125) := rfl
  have hInt19 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1065394810751770968241813789247651504003509523098125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3962967430349172744950049045873379453595334718025205661343958184498807078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73097995881773686113889 : Int) * (154562950601794457500419519953601722605733303779447 : Int) * (3962967430349172744950049045873379453595334718025205661343958184498807078125 : Int) = (11298241926564760934176615453073814577128498637006224501170072465779439383 : Int) * 3719717226286091373168225 * 1065394810751770968241813789247651504003509523098125 := rfl
  have hBridge23 : ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH3) = N3.frac (11298241926564760934176615453073814577128498637006224501170072465779439383) (3962967430349172744950049045873379453595334718025205661343958184498807078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3962967430349172744950049045873379453595334718025205661343958184498807078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3962967430349172744950049045873379453595334718025205661343958184498807078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3962967430349172744950049045873379453595334718025205661343958184498807078125 + (11298241926564760934176615453073814577128498637006224501170072465779439383 : Int) * 5) * (3962967430349172744950049045873379453595334718025205661343958184498807078125 : Int) = (803891727996399309924186424627749705296195442242047356769961709365540855008 : Int) * 5 * 3962967430349172744950049045873379453595334718025205661343958184498807078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH3)) = N3.frac (803891727996399309924186424627749705296195442242047356769961709365540855008) (3962967430349172744950049045873379453595334718025205661343958184498807078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3962967430349172744950049045873379453595334718025205661343958184498807078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3962967430349172744950049045873379453595334718025205661343958184498807078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (803891727996399309924186424627749705296195442242047356769961709365540855008 : Int) * 3962967430349172744950049045873379453595334718025205661343958184498807078125 = (803891727996399309924186424627749705296195442242047356769961709365540855008 : Int) * 3962967430349172744950049045873379453595334718025205661343958184498807078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH3)) = q11EdgeS004G016082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 2 3 q11EdgeS004G016082P07LogH3 q11EdgeS004G016082P07LogH2 q11EdgeS004G016082P07LogH3_exact hBridge32
theorem q11EdgeS004G016082P07LogH1_exact : hsum (q11EdgeS004G016082P07LogY ^ 2) 1 5 = q11EdgeS004G016082P07LogH1 := by
  have hBridge1 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt2 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge6 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge8 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogH1 = N3.frac (4972468946849320678410006749385162523803290903410014581260021711570156183749534586075331580704865487) (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P07LogH2 = N3.frac (803891727996399309924186424627749705296195442242047356769961709365540855008) (3962967430349172744950049045873379453595334718025205661343958184498807078125) := rfl
  have hInt19 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3962967430349172744950049045873379453595334718025205661343958184498807078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73097995881773686113889 : Int) * (803891727996399309924186424627749705296195442242047356769961709365540855008 : Int) * (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 : Int) = (58762874222472729006690468895995290022120471194901729543582481868504480552958359181927801924006112 : Int) * 3719717226286091373168225 * 3962967430349172744950049045873379453595334718025205661343958184498807078125 := rfl
  have hBridge23 : ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH2) = N3.frac (58762874222472729006690468895995290022120471194901729543582481868504480552958359181927801924006112) (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 + (58762874222472729006690468895995290022120471194901729543582481868504480552958359181927801924006112 : Int) * 3) * (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 : Int) = (4972468946849320678410006749385162523803290903410014581260021711570156183749534586075331580704865487 : Int) * 3 * 14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH2)) = N3.frac (4972468946849320678410006749385162523803290903410014581260021711570156183749534586075331580704865487) (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4972468946849320678410006749385162523803290903410014581260021711570156183749534586075331580704865487 : Int) * 14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 = (4972468946849320678410006749385162523803290903410014581260021711570156183749534586075331580704865487 : Int) * 14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH2)) = q11EdgeS004G016082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 1 4 q11EdgeS004G016082P07LogH2 q11EdgeS004G016082P07LogH1 q11EdgeS004G016082P07LogH2_exact hBridge32
theorem q11EdgeS004G016082P07LogH0_exact : hsum (q11EdgeS004G016082P07LogY ^ 2) 0 6 = q11EdgeS004G016082P07LogH0 := by
  have hBridge1 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt2 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge6 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge8 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P07LogH0 = N3.frac (55196268884369026096477442900311308959524912444375161463712079084582986377792159921722803111246866531173390498198317337527068) (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P07LogH1 = N3.frac (4972468946849320678410006749385162523803290903410014581260021711570156183749534586075331580704865487) (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125) := rfl
  have hInt19 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73097995881773686113889 : Int) * (4972468946849320678410006749385162523803290903410014581260021711570156183749534586075331580704865487 : Int) * (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 : Int) = (363477514599039181053984378401857416672830590444828062314423685102105738565310638874795587868886499908267722001071507448943 : Int) * 3719717226286091373168225 * 14741118217880543848209948841467501701343511296645338555149317689104955109589728680680211336342578125 := rfl
  have hBridge23 : ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH1) = N3.frac (363477514599039181053984378401857416672830590444828062314423685102105738565310638874795587868886499908267722001071507448943) (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 + (363477514599039181053984378401857416672830590444828062314423685102105738565310638874795587868886499908267722001071507448943 : Int) * 1) * (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 : Int) = (55196268884369026096477442900311308959524912444375161463712079084582986377792159921722803111246866531173390498198317337527068 : Int) * 1 * 54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH1)) = N3.frac (55196268884369026096477442900311308959524912444375161463712079084582986377792159921722803111246866531173390498198317337527068) (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55196268884369026096477442900311308959524912444375161463712079084582986377792159921722803111246866531173390498198317337527068 : Int) * 54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 = (55196268884369026096477442900311308959524912444375161463712079084582986377792159921722803111246866531173390498198317337527068 : Int) * 54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P07LogY ^ 2) * q11EdgeS004G016082P07LogH1)) = q11EdgeS004G016082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 0 5 q11EdgeS004G016082P07LogH1 q11EdgeS004G016082P07LogH0 q11EdgeS004G016082P07LogH1_exact hBridge32
theorem q11EdgeS004G016082P07LogP0_exact : (q11EdgeS004G016082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P07LogP0 := by
  have hBridge1 : q11EdgeS004G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P07LogP1_exact : (q11EdgeS004G016082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P07LogP1 := by
  have hBridge1 : q11EdgeS004G016082P07LogP1 = N3.frac (73097995881773686113889) (3719717226286091373168225) := rfl
  have hBridge2 : q11EdgeS004G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt4 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge8 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge10 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (73097995881773686113889 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1 * 3719717226286091373168225 := rfl
  have hBridge15 : (q11EdgeS004G016082P07LogP0 * (q11EdgeS004G016082P07LogY ^ 2)) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73097995881773686113889 : Int) * 3719717226286091373168225 = (73097995881773686113889 : Int) * 3719717226286091373168225 := rfl
  have hBridge19 : (q11EdgeS004G016082P07LogP0 * (q11EdgeS004G016082P07LogY ^ 2)) = q11EdgeS004G016082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 0 q11EdgeS004G016082P07LogP0 q11EdgeS004G016082P07LogP1 q11EdgeS004G016082P07LogP0_exact hBridge19
theorem q11EdgeS004G016082P07LogP2_exact : (q11EdgeS004G016082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P07LogP2 := by
  have hBridge1 : q11EdgeS004G016082P07LogP2 = N3.frac (5343317001931802774894088627985242662678704321) (13836296243529493094049529730488980571474149650625) := rfl
  have hBridge2 : q11EdgeS004G016082P07LogP1 = N3.frac (73097995881773686113889) (3719717226286091373168225) := rfl
  have hBridge3 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt4 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge8 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge10 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge9.trans hBridge8
  have hInt11 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13836296243529493094049529730488980571474149650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73097995881773686113889 : Int) * (73097995881773686113889 : Int) * (13836296243529493094049529730488980571474149650625 : Int) = (5343317001931802774894088627985242662678704321 : Int) * 3719717226286091373168225 * 3719717226286091373168225 := rfl
  have hBridge15 : (q11EdgeS004G016082P07LogP1 * (q11EdgeS004G016082P07LogY ^ 2)) = N3.frac (5343317001931802774894088627985242662678704321) (13836296243529493094049529730488980571474149650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13836296243529493094049529730488980571474149650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13836296243529493094049529730488980571474149650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5343317001931802774894088627985242662678704321 : Int) * 13836296243529493094049529730488980571474149650625 = (5343317001931802774894088627985242662678704321 : Int) * 13836296243529493094049529730488980571474149650625 := rfl
  have hBridge19 : (q11EdgeS004G016082P07LogP1 * (q11EdgeS004G016082P07LogY ^ 2)) = q11EdgeS004G016082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 1 q11EdgeS004G016082P07LogP1 q11EdgeS004G016082P07LogP2 q11EdgeS004G016082P07LogP1_exact hBridge19
theorem q11EdgeS004G016082P07LogP3_exact : (q11EdgeS004G016082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P07LogP3 := by
  have hBridge1 : q11EdgeS004G016082P07LogP3 = N3.frac (390585764202222238448614099534422003569417651090203439442112162414369) (51467109485054191492857779816537395501238113221106567030441015383101390625) := rfl
  have hBridge2 : q11EdgeS004G016082P07LogP2 = N3.frac (5343317001931802774894088627985242662678704321) (13836296243529493094049529730488980571474149650625) := rfl
  have hBridge3 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt4 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge8 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge10 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge9.trans hBridge8
  have hInt11 : (13836296243529493094049529730488980571474149650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51467109485054191492857779816537395501238113221106567030441015383101390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5343317001931802774894088627985242662678704321 : Int) * (73097995881773686113889 : Int) * (51467109485054191492857779816537395501238113221106567030441015383101390625 : Int) = (390585764202222238448614099534422003569417651090203439442112162414369 : Int) * 13836296243529493094049529730488980571474149650625 * 3719717226286091373168225 := rfl
  have hBridge15 : (q11EdgeS004G016082P07LogP2 * (q11EdgeS004G016082P07LogY ^ 2)) = N3.frac (390585764202222238448614099534422003569417651090203439442112162414369) (51467109485054191492857779816537395501238113221106567030441015383101390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51467109485054191492857779816537395501238113221106567030441015383101390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51467109485054191492857779816537395501238113221106567030441015383101390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (390585764202222238448614099534422003569417651090203439442112162414369 : Int) * 51467109485054191492857779816537395501238113221106567030441015383101390625 = (390585764202222238448614099534422003569417651090203439442112162414369 : Int) * 51467109485054191492857779816537395501238113221106567030441015383101390625 := rfl
  have hBridge19 : (q11EdgeS004G016082P07LogP2 * (q11EdgeS004G016082P07LogY ^ 2)) = q11EdgeS004G016082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 2 q11EdgeS004G016082P07LogP2 q11EdgeS004G016082P07LogP3 q11EdgeS004G016082P07LogP2_exact hBridge19
theorem q11EdgeS004G016082P07LogP4_exact : (q11EdgeS004G016082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P07LogP4 := by
  have hBridge1 : q11EdgeS004G016082P07LogP4 = N3.frac (28551036583133469219209375891928946597519658761089782205110329789365937682326524559344071041) (191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625) := rfl
  have hBridge2 : q11EdgeS004G016082P07LogP3 = N3.frac (390585764202222238448614099534422003569417651090203439442112162414369) (51467109485054191492857779816537395501238113221106567030441015383101390625) := rfl
  have hBridge3 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt4 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge8 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge10 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge9.trans hBridge8
  have hInt11 : (51467109485054191492857779816537395501238113221106567030441015383101390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390585764202222238448614099534422003569417651090203439442112162414369 : Int) * (73097995881773686113889 : Int) * (191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625 : Int) = (28551036583133469219209375891928946597519658761089782205110329789365937682326524559344071041 : Int) * 51467109485054191492857779816537395501238113221106567030441015383101390625 * 3719717226286091373168225 := rfl
  have hBridge15 : (q11EdgeS004G016082P07LogP3 * (q11EdgeS004G016082P07LogY ^ 2)) = N3.frac (28551036583133469219209375891928946597519658761089782205110329789365937682326524559344071041) (191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28551036583133469219209375891928946597519658761089782205110329789365937682326524559344071041 : Int) * 191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625 = (28551036583133469219209375891928946597519658761089782205110329789365937682326524559344071041 : Int) * 191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625 := rfl
  have hBridge19 : (q11EdgeS004G016082P07LogP3 * (q11EdgeS004G016082P07LogY ^ 2)) = q11EdgeS004G016082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 3 q11EdgeS004G016082P07LogP3 q11EdgeS004G016082P07LogP4 q11EdgeS004G016082P07LogP3_exact hBridge19
theorem q11EdgeS004G016082P07LogP5_exact : (q11EdgeS004G016082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P07LogP5 := by
  have hBridge1 : q11EdgeS004G016082P07LogP5 = N3.frac (2087023554574260187600514451707623740633020530867810856453490909970520106475632702978764001199495614607564032788449) (712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625) := rfl
  have hBridge2 : q11EdgeS004G016082P07LogP4 = N3.frac (28551036583133469219209375891928946597519658761089782205110329789365937682326524559344071041) (191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625) := rfl
  have hBridge3 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt4 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge8 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge10 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge9.trans hBridge8
  have hInt11 : (191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28551036583133469219209375891928946597519658761089782205110329789365937682326524559344071041 : Int) * (73097995881773686113889 : Int) * (712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625 : Int) = (2087023554574260187600514451707623740633020530867810856453490909970520106475632702978764001199495614607564032788449 : Int) * 191443093738708361665064270668409113004461185670718682534406723235129287137528943904937809562890625 * 3719717226286091373168225 := rfl
  have hBridge15 : (q11EdgeS004G016082P07LogP4 * (q11EdgeS004G016082P07LogY ^ 2)) = N3.frac (2087023554574260187600514451707623740633020530867810856453490909970520106475632702978764001199495614607564032788449) (712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2087023554574260187600514451707623740633020530867810856453490909970520106475632702978764001199495614607564032788449 : Int) * 712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625 = (2087023554574260187600514451707623740633020530867810856453490909970520106475632702978764001199495614607564032788449 : Int) * 712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625 := rfl
  have hBridge19 : (q11EdgeS004G016082P07LogP4 * (q11EdgeS004G016082P07LogY ^ 2)) = q11EdgeS004G016082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 4 q11EdgeS004G016082P07LogP4 q11EdgeS004G016082P07LogP5 q11EdgeS004G016082P07LogP4_exact hBridge19
theorem q11EdgeS004G016082P07LogP6_exact : (q11EdgeS004G016082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P07LogP6 := by
  have hBridge1 : q11EdgeS004G016082P07LogP6 = N3.frac (152557239197433951045378059338816663738809202069888630659923429155386206773386558813941858159991970410441765396906417784691393083257668161) (2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625) := rfl
  have hBridge2 : q11EdgeS004G016082P07LogP5 = N3.frac (2087023554574260187600514451707623740633020530867810856453490909970520106475632702978764001199495614607564032788449) (712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625) := rfl
  have hBridge3 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hInt4 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge8 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge10 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge9.trans hBridge8
  have hInt11 : (712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2087023554574260187600514451707623740633020530867810856453490909970520106475632702978764001199495614607564032788449 : Int) * (73097995881773686113889 : Int) * (2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625 : Int) = (152557239197433951045378059338816663738809202069888630659923429155386206773386558813941858159991970410441765396906417784691393083257668161 : Int) * 712114173633376453447057902881940929127949114986108225992177342850401047262686354322701396407506234172274321768795400390625 * 3719717226286091373168225 := rfl
  have hBridge15 : (q11EdgeS004G016082P07LogP5 * (q11EdgeS004G016082P07LogY ^ 2)) = N3.frac (152557239197433951045378059338816663738809202069888630659923429155386206773386558813941858159991970410441765396906417784691393083257668161) (2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152557239197433951045378059338816663738809202069888630659923429155386206773386558813941858159991970410441765396906417784691393083257668161 : Int) * 2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625 = (152557239197433951045378059338816663738809202069888630659923429155386206773386558813941858159991970410441765396906417784691393083257668161 : Int) * 2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625 := rfl
  have hBridge19 : (q11EdgeS004G016082P07LogP5 * (q11EdgeS004G016082P07LogY ^ 2)) = q11EdgeS004G016082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07LogY ^ 2) 5 q11EdgeS004G016082P07LogP5 q11EdgeS004G016082P07LogP6 q11EdgeS004G016082P07LogP5_exact hBridge19
def q11EdgeS004G016082P07LogPositive : QI := ⟨((225906267409 : Rat) / 549755813888), ((56476566857 : Rat) / 137438953472)⟩
theorem q11EdgeS004G016082P07LogPositive_exact : logPos q11EdgeS004G016082P07LogArgument q11EdgeS004G016082P07LogK = q11EdgeS004G016082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P07LogArgument q11EdgeS004G016082P07LogK q11EdgeS004G016082P07LogDown q11EdgeS004G016082P07LogUp q11EdgeS004G016082P07LogY q11EdgeS004G016082P07LogH0 q11EdgeS004G016082P07LogP6 q11EdgeS004G016082P07LogPositive
    q11EdgeS004G016082P07LogDown_exact q11EdgeS004G016082P07LogUp_exact q11EdgeS004G016082P07LogY_exact q11EdgeS004G016082P07LogH0_exact q11EdgeS004G016082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P07LogDown = N3.frac (829145217359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082P07LogUp = N3.frac (51821576085) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G016082P07LogY = N3.frac (-270366410417) (1928656845135) := rfl
  have hBridge7 : q11EdgeS004G016082P07LogH0 = N3.frac (55196268884369026096477442900311308959524912444375161463712079084582986377792159921722803111246866531173390498198317337527068) (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125) := rfl
  have hBridge8 : q11EdgeS004G016082P07LogP6 = N3.frac (152557239197433951045378059338816663738809202069888630659923429155386206773386558813941858159991970410441765396906417784691393083257668161) (2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (829145217359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 829145217358 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1928656845135 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1928656845134 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-270366410417 : Int) * 1 < (0 : Int) * 1928656845135 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270366410416 rfl
  have hBridge16 : q11EdgeS004G016082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082P07LogY) = N3.frac (270366410417) (1928656845135) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-270366410417) (1928656845135))
  have hInt18 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-270366410417 : Int) * (55196268884369026096477442900311308959524912444375161463712079084582986377792159921722803111246866531173390498198317337527068 : Int) * (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 : Int) = (-14923217086678402825682803765168250175217401719271925587418622426102725352313675323721405979683054825172446020025294364336649982734667356 : Int) * 1928656845135 * 54832791369769986915423458521909451542852081853930333401397655399480880639226849282848007523377980031265122776197245830078125 := rfl
  have hBridge22 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0) = N3.frac (-14923217086678402825682803765168250175217401719271925587418622426102725352313675323721405979683054825172446020025294364336649982734667356) (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14923217086678402825682803765168250175217401719271925587418622426102725352313675323721405979683054825172446020025294364336649982734667356 : Int) * (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 : Int) = (-29846434173356805651365607530336500350434803438543851174837244852205450704627350647442811959366109650344892040050588728673299965469334712 : Int) * 1 * 105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) = N3.frac (-29846434173356805651365607530336500350434803438543851174837244852205450704627350647442811959366109650344892040050588728673299965469334712) (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5108748448673830713921991165706444397251182663528580774376745429354587412900084519404176142641847341905735218760440075335801964441694787098400267838460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270366410417 : Int) * (152557239197433951045378059338816663738809202069888630659923429155386206773386558813941858159991970410441765396906417784691393083257668161 : Int) * (5108748448673830713921991165706444397251182663528580774376745429354587412900084519404176142641847341905735218760440075335801964441694787098400267838460693359375 : Int) = (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137 : Int) * 1928656845135 * 2648863358746555124217136835421404850518803934096706686706462821616779076104551581922320494023566994476175814731913255593684253839644248808837890625 := rfl
  have hBridge32 : ((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) = N3.frac (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137) (5108748448673830713921991165706444397251182663528580774376745429354587412900084519404176142641847341905735218760440075335801964441694787098400267838460693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1928656845135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-270366410417 : Int) * (-270366410417 : Int) * (3719717226286091373168225 : Int) = (73097995881773686113889 : Int) * 1928656845135 * 1928656845135 := rfl
  have hBridge37 : (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) = N3.frac (73097995881773686113889) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082P07LogY ^ 2) = (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogY) := pow_two q11EdgeS004G016082P07LogY
  have hBridge39 : (q11EdgeS004G016082P07LogY ^ 2) = N3.frac (73097995881773686113889) (3719717226286091373168225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3719717226286091373168225 - (73097995881773686113889 : Int) * 1) * (3719717226286091373168225 : Int) = (3646619230404317687054336 : Int) * 1 * 3719717226286091373168225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2)) = N3.frac (3646619230404317687054336) (3719717226286091373168225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5108748448673830713921991165706444397251182663528580774376745429354587412900084519404176142641847341905735218760440075335801964441694787098400267838460693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3719717226286091373168225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5008353915878918906443921004372052518350646892418628760024507325166062463124975939905442899821012604420008650281706657350654231864176543412134713753600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3646619230404317687054336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137 : Int) * 3719717226286091373168225 * (5008353915878918906443921004372052518350646892418628760024507325166062463124975939905442899821012604420008650281706657350654231864176543412134713753600000000000 : Int) = (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137 : Int) * 5108748448673830713921991165706444397251182663528580774376745429354587412900084519404176142641847341905735218760440075335801964441694787098400267838460693359375 * (3646619230404317687054336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))) = N3.frac (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137) (5008353915878918906443921004372052518350646892418628760024507325166062463124975939905442899821012604420008650281706657350654231864176543412134713753600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5008353915878918906443921004372052518350646892418628760024507325166062463124975939905442899821012604420008650281706657350654231864176543412134713753600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137 : Int) * (2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000 : Int) = (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137 : Int) * 1 * 5008353915878918906443921004372052518350646892418628760024507325166062463124975939905442899821012604420008650281706657350654231864176543412134713753600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2)))) = N3.frac (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137) (2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G016082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G016082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51821576085 : Int) * 1099511627776 - (829145217359 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G016082P07LogUp - q11EdgeS004G016082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (829145217359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (829145217359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (829145217359 : Int) = (1 : Int) * 1099511627776 * (829145217359 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082P07LogUp - q11EdgeS004G016082P07LogDown) / q11EdgeS004G016082P07LogDown) = N3.frac (1) (829145217359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (38564325152267675579618191733664804391299981071623441452188706403778680966062314737271910328621797054034066607169141261600037585354159384273437295902720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29846434173356805651365607530336500350434803438543851174837244852205450704627350647442811959366109650344892040050588728673299965469334712 : Int) * 2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000 - (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137 : Int) * 105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875) * (38564325152267675579618191733664804391299981071623441452188706403778680966062314737271910328621797054034066607169141261600037585354159384273437295902720000000000 : Int) = (-10883858082191146075575404827911410063833265569259392199035581572990043064756962037927646977018244900959099390246010828263943002904169967873611520236080813841433 : Int) * 105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 * 2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) = N3.frac (-10883858082191146075575404827911410063833265569259392199035581572990043064756962037927646977018244900959099390246010828263943002904169967873611520236080813841433) (38564325152267675579618191733664804391299981071623441452188706403778680966062314737271910328621797054034066607169141261600037585354159384273437295902720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38564325152267675579618191733664804391299981071623441452188706403778680966062314737271910328621797054034066607169141261600037585354159384273437295902720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1883023689075570096661044518245351776918944388262863352157651679872005906546011461780854996514736184279007158553180725664064335222371063685226430464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10883858082191146075575404827911410063833265569259392199035581572990043064756962037927646977018244900959099390246010828263943002904169967873611520236080813841433 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 38564325152267675579618191733664804391299981071623441452188706403778680966062314737271910328621797054034066607169141261600037585354159384273437295902720000000000) * (1883023689075570096661044518245351776918944388262863352157651679872005906546011461780854996514736184279007158553180725664064335222371063685226430464000000000000000000000 : Int) = (773774178090828947140436010283903484095551923576124145969753723686195312994415526270249504987489546142565029542828697004193238840766098478321397181671833929519694176363 : Int) * 38564325152267675579618191733664804391299981071623441452188706403778680966062314737271910328621797054034066607169141261600037585354159384273437295902720000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) + ((q11EdgeS004G016082P07LogK : Rat) * L2.lo)) = N3.frac (773774178090828947140436010283903484095551923576124145969753723686195312994415526270249504987489546142565029542828697004193238840766098478321397181671833929519694176363) (1883023689075570096661044518245351776918944388262863352157651679872005906546011461780854996514736184279007158553180725664064335222371063685226430464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29846434173356805651365607530336500350434803438543851174837244852205450704627350647442811959366109650344892040050588728673299965469334712 : Int) * 2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000 + (41246353144937867301584570582125485767525570417683795434482987400819170846634255673281513164859989521414018285578029452917141122035517761379319633137 : Int) * 105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875) * (64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000 : Int) = (-18139763468201263997852197525037675483173001012699341050284867789346611754686219293085519837135290492469019521644098441780232826257203368858195955309329615234689 : Int) * 105753638413166238174910837585436413088775254448368058718018315662348693370402757263443775457758919725228820356299012815114510853076171875 * 2504176957939459453221960502186026259175323446209314380012253662583031231562487969952721449910506302210004325140853328675327115932088271706067356876800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) = N3.frac (-18139763468201263997852197525037675483173001012699341050284867789346611754686219293085519837135290492469019521644098441780232826257203368858195955309329615234689) (64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (829145217359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18139763468201263997852197525037675483173001012699341050284867789346611754686219293085519837135290492469019521644098441780232826257203368858195955309329615234689 : Int) * 829145217359 + (1 : Int) * 64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000) * (64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000 : Int) = (-18139763468123745761108934236927153665548183178014953028943031956554736110662958754790187680242325377260342488740052005164217751673651075548926755232529615234689 : Int) * 64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000 * 829145217359 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) + ((q11EdgeS004G016082P07LogUp - q11EdgeS004G016082P07LogDown) / q11EdgeS004G016082P07LogDown)) = N3.frac (-18139763468123745761108934236927153665548183178014953028943031956554736110662958754790187680242325377260342488740052005164217751673651075548926755232529615234689) (64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (627674563025190032220348172748450592306314796087621117385883893290668635515337153926951665504912061426335719517726908554688111740790354561742143488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18139763468123745761108934236927153665548183178014953028943031956554736110662958754790187680242325377260342488740052005164217751673651075548926755232529615234689 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000) * (627674563025190032220348172748450592306314796087621117385883893290668635515337153926951665504912061426335719517726908554688111740790354561742143488000000000000000000000 : Int) = (257924726051710212506262013371121889556654903141652143481797178405307696125276781729687872916385056874021771034631073191167381998145152354197228498739524136742454004359 : Int) * 64273875253779459299363652889441340652166635119372402420314510672964468276770524562119850547702995090056777678615235436000062642256932307122395493171200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) + ((q11EdgeS004G016082P07LogUp - q11EdgeS004G016082P07LogDown) / q11EdgeS004G016082P07LogDown)) + ((q11EdgeS004G016082P07LogK : Rat) * L2.hi)) = N3.frac (257924726051710212506262013371121889556654903141652143481797178405307696125276781729687872916385056874021771034631073191167381998145152354197228498739524136742454004359) (627674563025190032220348172748450592306314796087621117385883893290668635515337153926951665504912061426335719517726908554688111740790354561742143488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1883023689075570096661044518245351776918944388262863352157651679872005906546011461780854996514736184279007158553180725664064335222371063685226430464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (451812534818 : Int) * 1883023689075570096661044518245351776918944388262863352157651679872005906546011461780854996514736184279007158553180725664064335222371063685226430464000000000000000000000 ≤ (773774178090828947140436010283903484095551923576124145969753723686195312994415526270249504987489546142565029542828697004193238840766098478321397181671833929519694176363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109031116693256193645759713329292426491551951156551754759077175930162392240098911829350485351751342288896631864029106414730220978814057080761021345345401702589753458688 rfl
  have hInt115 : (773774178090828947140436010283903484095551923576124145969753723686195312994415526270249504987489546142565029542828697004193238840766098478321397181671833929519694176363 : Int) * 1099511627776 < ((451812534818 : Int)+1) * 1883023689075570096661044518245351776918944388262863352157651679872005906546011461780854996514736184279007158553180725664064335222371063685226430464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1773992572382313903015284804916059350427392437106311597398574503941843514305912549951504511162984841990110526689151619249334114243557006604465409118654598297410246541311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) + ((q11EdgeS004G016082P07LogK : Rat) * L2.lo))) = N3.frac (451812534818) 1099511627776 := root129_rdn_cert (451812534818 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (627674563025190032220348172748450592306314796087621117385883893290668635515337153926951665504912061426335719517726908554688111740790354561742143488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((451812534856 : Int)-1) * 627674563025190032220348172748450592306314796087621117385883893290668635515337153926951665504912061426335719517726908554688111740790354561742143488000000000000000000000 < (257924726051710212506262013371121889556654903141652143481797178405307696125276781729687872916385056874021771034631073191167381998145152354197228498739524136742454004359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379203625848387074692411594100278882829030852686610831930417314814883552450420479863176298261807348415086290313822846916999082011982758202499673577336812417573489475583 rfl
  have hInt119 : (257924726051710212506262013371121889556654903141652143481797178405307696125276781729687872916385056874021771034631073191167381998145152354197228498739524136742454004359 : Int) * 1099511627776 ≤ (451812534856 : Int) * 627674563025190032220348172748450592306314796087621117385883893290668635515337153926951665504912061426335719517726908554688111740790354561742143488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248470937176802957527936578648171709477283943401010285455466578475785083064916674063775367243104713011249429203904061637689029728807596359242469910663187582426510524416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) + ((q11EdgeS004G016082P07LogUp - q11EdgeS004G016082P07LogDown) / q11EdgeS004G016082P07LogDown)) + ((q11EdgeS004G016082P07LogK : Rat) * L2.hi))) = N3.frac (451812534856) 1099511627776 := root129_rup_cert (451812534856 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082P07LogPositive.lo = N3.frac (225906267409) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G016082P07LogPositive.hi = N3.frac (56476566857) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (451812534818 : Int) * 549755813888 = (225906267409 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) + ((q11EdgeS004G016082P07LogK : Rat) * L2.lo))) = q11EdgeS004G016082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (451812534856 : Int) * 137438953472 = (56476566857 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082P07LogY * q11EdgeS004G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P07LogY) * q11EdgeS004G016082P07LogP6) / ((1 : Rat) - (q11EdgeS004G016082P07LogY ^ 2))))) + ((q11EdgeS004G016082P07LogUp - q11EdgeS004G016082P07LogDown) / q11EdgeS004G016082P07LogDown)) + ((q11EdgeS004G016082P07LogK : Rat) * L2.hi))) = q11EdgeS004G016082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082P07LogValue : QI := ⟨((225906267409 : Rat) / 549755813888), ((56476566857 : Rat) / 137438953472)⟩
theorem q11EdgeS004G016082P07LogValue_exact : logI q11EdgeS004G016082P07LogArgument = q11EdgeS004G016082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P07LogArgument q11EdgeS004G016082P07LogK q11EdgeS004G016082P07LogPositive q11EdgeS004G016082P07LogValue q11EdgeS004G016082P07LogK_exact q11EdgeS004G016082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P07LogArgument = N3.frac (701252659330694158736961130414321) (464958029546735855429133025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt7 : (0 : Int) * 464958029546735855429133025000000 < (701252659330694158736961130414321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701252659330694158736961130414320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P07LogPositive.lo = N3.frac (225906267409) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G016082P07LogPositive.hi = N3.frac (56476566857) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G016082P07LogValue.lo = N3.frac (225906267409) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G016082P07LogValue.hi = N3.frac (56476566857) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (225906267409 : Int) * 549755813888 = (225906267409 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G016082P07LogPositive.lo = q11EdgeS004G016082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56476566857 : Int) * 137438953472 = (56476566857 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G016082P07LogPositive.hi = q11EdgeS004G016082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P07AtanMagnitude : Rat := ((21266283602402639 : Rat) / 15779665429687500)
def q11EdgeS004G016082P07AtanReduced : Rat := ((15779665429687500 : Rat) / 21266283602402639)
def q11EdgeS004G016082P07AtanRatio : Rat := ((-680189088457917 : Rat) / 132404130698673056)
def q11EdgeS004G016082P07AtanDown : Rat := ((-1412108157 : Rat) / 274877906944)
def q11EdgeS004G016082P07AtanUp : Rat := ((-5648432627 : Rat) / 1099511627776)
def q11EdgeS004G016082P07AtanIndex : Nat := 3
theorem q11EdgeS004G016082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P07AtanArgument = q11EdgeS004G016082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P07AtanArgument = N3.frac (21266283602402639) (15779665429687500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt5 : (0 : Int) * 15779665429687500 ≤ (21266283602402639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21266283602402639 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P07AtanMagnitude = N3.frac (21266283602402639) (15779665429687500) := rfl
  have hInt8 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21266283602402639 : Int) * 15779665429687500 = (21266283602402639 : Int) * 15779665429687500 := rfl
  have hBridge11 : q11EdgeS004G016082P07AtanArgument = q11EdgeS004G016082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P07AtanMagnitude = q11EdgeS004G016082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P07AtanMagnitude = N3.frac (21266283602402639) (15779665429687500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt5 : (1 : Int) * 15779665429687500 < (21266283602402639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5486618172715138 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15779665429687500 * (21266283602402639 : Int) = (15779665429687500 : Int) * 1 * (21266283602402639 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P07AtanMagnitude) = N3.frac (15779665429687500) (21266283602402639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P07AtanReduced = N3.frac (15779665429687500) (21266283602402639) := rfl
  have hInt14 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15779665429687500 : Int) * 21266283602402639 = (15779665429687500 : Int) * 21266283602402639 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P07AtanMagnitude) = q11EdgeS004G016082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P07AtanIndex_exact : atIdx q11EdgeS004G016082P07AtanReduced = q11EdgeS004G016082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P07AtanReduced = N3.frac (15779665429687500) (21266283602402639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (21266283602402639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21266283602402638 rfl
  have hInt12 : (1 : Int) * 21266283602402639 ≤ (15779665429687500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104971039835097361 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (21266283602402639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21266283602402638 rfl
  have hInt24 : (3 : Int) * 21266283602402639 ≤ (15779665429687500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62438472630292083 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (21266283602402639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21266283602402638 rfl
  have hInt36 : (5 : Int) * 21266283602402639 ≤ (15779665429687500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19905905425486805 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G016082P07AtanIndex]
theorem q11EdgeS004G016082P07AtanRatio_exact : (q11EdgeS004G016082P07AtanReduced - (q11EdgeS004G016082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P07AtanReduced * ((q11EdgeS004G016082P07AtanIndex : Rat) / 4)) = q11EdgeS004G016082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P07AtanReduced = N3.frac (15779665429687500) (21266283602402639) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G016082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G016082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85065134409610556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15779665429687500 : Int) * 4 - (3 : Int) * 21266283602402639) * (85065134409610556 : Int) = (-680189088457917 : Int) * 21266283602402639 * 4 := rfl
  have hBridge16 : (q11EdgeS004G016082P07AtanReduced - ((q11EdgeS004G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-680189088457917) (85065134409610556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15779665429687500 : Int) * (3 : Int) * (21266283602402639 : Int) = (11834749072265625 : Int) * 21266283602402639 * 4 := rfl
  have hBridge22 : (q11EdgeS004G016082P07AtanReduced * ((q11EdgeS004G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (11834749072265625) (21266283602402639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 21266283602402639 + (11834749072265625 : Int) * 1) * (21266283602402639 : Int) = (33101032674668264 : Int) * 1 * 21266283602402639 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P07AtanReduced * ((q11EdgeS004G016082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33101032674668264) (21266283602402639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (85065134409610556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21266283602402639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (132404130698673056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33101032674668264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-680189088457917 : Int) * 21266283602402639 * (132404130698673056 : Int) = (-680189088457917 : Int) * 85065134409610556 * (33101032674668264 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P07AtanReduced - ((q11EdgeS004G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P07AtanReduced * ((q11EdgeS004G016082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-680189088457917) (132404130698673056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P07AtanRatio = N3.frac (-680189088457917) (132404130698673056) := rfl
  have hInt35 : (132404130698673056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (132404130698673056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-680189088457917 : Int) * 132404130698673056 = (-680189088457917 : Int) * 132404130698673056 := rfl
  have hBridge38 : ((q11EdgeS004G016082P07AtanReduced - ((q11EdgeS004G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P07AtanReduced * ((q11EdgeS004G016082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P07AtanDown_exact : rdn q11EdgeS004G016082P07AtanRatio = q11EdgeS004G016082P07AtanDown := by
  have hBridge1 : q11EdgeS004G016082P07AtanRatio = N3.frac (-680189088457917) (132404130698673056) := rfl
  have hInt2 : 0 < (132404130698673056 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-5648432628 : Int) * 132404130698673056 ≤ (-680189088457917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74523351470568576 rfl
  have hInt4 : (-680189088457917 : Int) * 1099511627776 < ((-5648432628 : Int)+1) * 132404130698673056 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57880779228104479 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P07AtanRatio) = N3.frac (-5648432628) 1099511627776 := root129_rdn_cert (-5648432628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5648432628 : Int) * 274877906944 = (-1412108157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P07AtanRatio) = q11EdgeS004G016082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P07AtanUp_exact : rup q11EdgeS004G016082P07AtanRatio = q11EdgeS004G016082P07AtanUp := by
  have hBridge1 : q11EdgeS004G016082P07AtanRatio = N3.frac (-680189088457917) (132404130698673056) := rfl
  have hInt2 : 0 < (132404130698673056 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-5648432627 : Int)-1) * 132404130698673056 < (-680189088457917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74523351470568575 rfl
  have hInt4 : (-680189088457917 : Int) * 1099511627776 ≤ (-5648432627 : Int) * 132404130698673056 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57880779228104480 rfl
  have hBridge5 : (rup q11EdgeS004G016082P07AtanRatio) = N3.frac (-5648432627) 1099511627776 := root129_rup_cert (-5648432627 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P07AtanUp = N3.frac (-5648432627) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5648432627 : Int) * 1099511627776 = (-5648432627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P07AtanRatio) = q11EdgeS004G016082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P07AtanH0 : Rat := ((948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G016082P07AtanH1 : Rat := ((12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G016082P07AtanH2 : Rat := ((33214028186237339114241506589058747899837202056527474819355272542949717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G016082P07AtanH3 : Rat := ((62797609474566802814712770852954725522624265271 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G016082P07AtanH4 : Rat := ((831118554540033964180655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G016082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P07AtanP1 : Rat := ((1994049447065936649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G016082P07AtanP2 : Rat := ((3976233197343967685955313847681349201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G016082P07AtanP3 : Rat := ((7928805608568960125640480174256614365327346433112767449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G016082P07AtanP4 : Rat := ((15810430439660232272299892928390217752714668346260883432179609227703338401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G016082P07AtanP5 : Rat := ((31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G016082P07AtanP6 : Rat := ((62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G016082P07AtanH6_exact : hsum (-q11EdgeS004G016082P07AtanDown ^ 2) 6 0 = q11EdgeS004G016082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge8 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (-1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P07AtanH5_exact : hsum (-q11EdgeS004G016082P07AtanDown ^ 2) 5 1 = q11EdgeS004G016082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge8 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (-1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1994049447065936649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH6)) = q11EdgeS004G016082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P07AtanDown ^ 2) 5 0 q11EdgeS004G016082P07AtanH6 q11EdgeS004G016082P07AtanH5 q11EdgeS004G016082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61f253473f36b426 : q11EdgeS004G016082P07AtanH4 = N3.frac (831118554540033964180655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanH4_exact : hsum (-q11EdgeS004G016082P07AtanDown ^ 2) 4 2 = q11EdgeS004G016082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge8 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (-1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P07AtanH4 = N3.frac (831118554540033964180655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_61f253473f36b426
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1994049447065936649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1994049447065936649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH5) = N3.frac (-1994049447065936649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1994049447065936649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831118554540033964180655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH5)) = N3.frac (831118554540033964180655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831118554540033964180655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831118554540033964180655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH5)) = q11EdgeS004G016082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P07AtanDown ^ 2) 4 1 q11EdgeS004G016082P07AtanH5 q11EdgeS004G016082P07AtanH4 q11EdgeS004G016082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80ca07bd8d8a0d29 : q11EdgeS004G016082P07AtanH3 = N3.frac (62797609474566802814712770852954725522624265271) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanH3_exact : hsum (-q11EdgeS004G016082P07AtanDown ^ 2) 3 3 = q11EdgeS004G016082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge8 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (-1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P07AtanH3 = N3.frac (62797609474566802814712770852954725522624265271) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_80ca07bd8d8a0d29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P07AtanH4 = N3.frac (831118554540033964180655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_61f253473f36b426
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1994049447065936649 : Int) * (831118554540033964180655 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-184143499347421693115971831865782602369455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH4) = N3.frac (-184143499347421693115971831865782602369455) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-184143499347421693115971831865782602369455 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62797609474566802814712770852954725522624265271 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH4)) = N3.frac (62797609474566802814712770852954725522624265271) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62797609474566802814712770852954725522624265271 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62797609474566802814712770852954725522624265271 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH4)) = q11EdgeS004G016082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P07AtanDown ^ 2) 3 2 q11EdgeS004G016082P07AtanH4 q11EdgeS004G016082P07AtanH3 q11EdgeS004G016082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5ae25ee80661a35b : q11EdgeS004G016082P07AtanH2 = N3.frac (33214028186237339114241506589058747899837202056527474819355272542949717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanH2_exact : hsum (-q11EdgeS004G016082P07AtanDown ^ 2) 2 4 = q11EdgeS004G016082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge8 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (-1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P07AtanH2 = N3.frac (33214028186237339114241506589058747899837202056527474819355272542949717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5ae25ee80661a35b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P07AtanH3 = N3.frac (62797609474566802814712770852954725522624265271) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_80ca07bd8d8a0d29
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1994049447065936649 : Int) * (62797609474566802814712770852954725522624265271 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-125221538449822557651199629887418016751974408502095472875056816879 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH3) = N3.frac (-125221538449822557651199629887418016751974408502095472875056816879) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-125221538449822557651199629887418016751974408502095472875056816879 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33214028186237339114241506589058747899837202056527474819355272542949717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH3)) = N3.frac (33214028186237339114241506589058747899837202056527474819355272542949717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33214028186237339114241506589058747899837202056527474819355272542949717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33214028186237339114241506589058747899837202056527474819355272542949717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH3)) = q11EdgeS004G016082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P07AtanDown ^ 2) 2 3 q11EdgeS004G016082P07AtanH3 q11EdgeS004G016082P07AtanH2 q11EdgeS004G016082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_63db94438856495d : q11EdgeS004G016082P07AtanH1 = N3.frac (12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanH1_exact : hsum (-q11EdgeS004G016082P07AtanDown ^ 2) 1 5 = q11EdgeS004G016082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge8 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (-1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P07AtanH1 = N3.frac (12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_63db94438856495d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P07AtanH2 = N3.frac (33214028186237339114241506589058747899837202056527474819355272542949717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5ae25ee80661a35b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1994049447065936649 : Int) * (33214028186237339114241506589058747899837202056527474819355272542949717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-66230414539599000789896784098229165621376738051496926652985136376823333944620311914478333 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH2) = N3.frac (-66230414539599000789896784098229165621376738051496926652985136376823333944620311914478333) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-66230414539599000789896784098229165621376738051496926652985136376823333944620311914478333 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH2)) = N3.frac (12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH2)) = q11EdgeS004G016082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P07AtanDown ^ 2) 1 4 q11EdgeS004G016082P07AtanH2 q11EdgeS004G016082P07AtanH1 q11EdgeS004G016082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a4e49180e315f116 : q11EdgeS004G016082P07AtanH0 = N3.frac (948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanH0_exact : hsum (-q11EdgeS004G016082P07AtanDown ^ 2) 0 6 = q11EdgeS004G016082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge8 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (-1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P07AtanH0 = N3.frac (948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a4e49180e315f116
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P07AtanH1 = N3.frac (12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_63db94438856495d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1994049447065936649 : Int) * (12547942922976815494411255750249474784580181174768012813138666212613858336540320249153984401161 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-8340406215792283946212050812584430579428661893337060107268385937622558487634614945233529261199259008125942683163 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH1) = N3.frac (-8340406215792283946212050812584430579428661893337060107268385937622558487634614945233529261199259008125942683163) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-8340406215792283946212050812584430579428661893337060107268385937622558487634614945233529261199259008125942683163 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH1)) = N3.frac (948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P07AtanDown ^ 2)) * q11EdgeS004G016082P07AtanH1)) = q11EdgeS004G016082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P07AtanDown ^ 2) 0 5 q11EdgeS004G016082P07AtanH1 q11EdgeS004G016082P07AtanH0 q11EdgeS004G016082P07AtanH1_exact hBridge33
theorem q11EdgeS004G016082P07AtanP0_exact : (q11EdgeS004G016082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c4918694e005b561 : q11EdgeS004G016082P07AtanP1 = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanP1_exact : (q11EdgeS004G016082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P07AtanP1 = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c4918694e005b561
  have hBridge2 : q11EdgeS004G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge10 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1994049447065936649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P07AtanP0 * (q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1994049447065936649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1994049447065936649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P07AtanP0 * (q11EdgeS004G016082P07AtanDown ^ 2)) = q11EdgeS004G016082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07AtanDown ^ 2) 0 q11EdgeS004G016082P07AtanP0 q11EdgeS004G016082P07AtanP1 q11EdgeS004G016082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_28f090e4d1815564 : q11EdgeS004G016082P07AtanP2 = N3.frac (3976233197343967685955313847681349201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanP2_exact : (q11EdgeS004G016082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P07AtanP2 = N3.frac (3976233197343967685955313847681349201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_28f090e4d1815564
  have hBridge2 : q11EdgeS004G016082P07AtanP1 = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c4918694e005b561
  have hBridge3 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge10 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1994049447065936649 : Int) * (1994049447065936649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (3976233197343967685955313847681349201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P07AtanP1 * (q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (3976233197343967685955313847681349201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3976233197343967685955313847681349201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (3976233197343967685955313847681349201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P07AtanP1 * (q11EdgeS004G016082P07AtanDown ^ 2)) = q11EdgeS004G016082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07AtanDown ^ 2) 1 q11EdgeS004G016082P07AtanP1 q11EdgeS004G016082P07AtanP2 q11EdgeS004G016082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87ef3bfa5e2648ee : q11EdgeS004G016082P07AtanP3 = N3.frac (7928805608568960125640480174256614365327346433112767449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanP3_exact : (q11EdgeS004G016082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P07AtanP3 = N3.frac (7928805608568960125640480174256614365327346433112767449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_87ef3bfa5e2648ee
  have hBridge2 : q11EdgeS004G016082P07AtanP2 = N3.frac (3976233197343967685955313847681349201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_28f090e4d1815564
  have hBridge3 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge10 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3976233197343967685955313847681349201 : Int) * (1994049447065936649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (7928805608568960125640480174256614365327346433112767449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P07AtanP2 * (q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (7928805608568960125640480174256614365327346433112767449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7928805608568960125640480174256614365327346433112767449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (7928805608568960125640480174256614365327346433112767449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P07AtanP2 * (q11EdgeS004G016082P07AtanDown ^ 2)) = q11EdgeS004G016082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07AtanDown ^ 2) 2 q11EdgeS004G016082P07AtanP2 q11EdgeS004G016082P07AtanP3 q11EdgeS004G016082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37047714e0710709 : q11EdgeS004G016082P07AtanP4 = N3.frac (15810430439660232272299892928390217752714668346260883432179609227703338401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanP4_exact : (q11EdgeS004G016082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P07AtanP4 = N3.frac (15810430439660232272299892928390217752714668346260883432179609227703338401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_37047714e0710709
  have hBridge2 : q11EdgeS004G016082P07AtanP3 = N3.frac (7928805608568960125640480174256614365327346433112767449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_87ef3bfa5e2648ee
  have hBridge3 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge10 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7928805608568960125640480174256614365327346433112767449 : Int) * (1994049447065936649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (15810430439660232272299892928390217752714668346260883432179609227703338401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P07AtanP3 * (q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (15810430439660232272299892928390217752714668346260883432179609227703338401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15810430439660232272299892928390217752714668346260883432179609227703338401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (15810430439660232272299892928390217752714668346260883432179609227703338401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P07AtanP3 * (q11EdgeS004G016082P07AtanDown ^ 2)) = q11EdgeS004G016082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07AtanDown ^ 2) 3 q11EdgeS004G016082P07AtanP3 q11EdgeS004G016082P07AtanP4 q11EdgeS004G016082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fc41079b198362a5 : q11EdgeS004G016082P07AtanP5 = N3.frac (31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanP5_exact : (q11EdgeS004G016082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P07AtanP5 = N3.frac (31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fc41079b198362a5
  have hBridge2 : q11EdgeS004G016082P07AtanP4 = N3.frac (15810430439660232272299892928390217752714668346260883432179609227703338401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_37047714e0710709
  have hBridge3 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge10 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15810430439660232272299892928390217752714668346260883432179609227703338401 : Int) * (1994049447065936649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P07AtanP4 * (q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P07AtanP4 * (q11EdgeS004G016082P07AtanDown ^ 2)) = q11EdgeS004G016082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07AtanDown ^ 2) 4 q11EdgeS004G016082P07AtanP4 q11EdgeS004G016082P07AtanP5 q11EdgeS004G016082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bd665118d3f2c4e8 : q11EdgeS004G016082P07AtanP6 = N3.frac (62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanP6_exact : (q11EdgeS004G016082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P07AtanP6 = N3.frac (62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bd665118d3f2c4e8
  have hBridge2 : q11EdgeS004G016082P07AtanP5 = N3.frac (31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fc41079b198362a5
  have hBridge3 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1412108157 : Int) * (-1412108157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1994049447065936649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P07AtanDown ^ 2) = (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanDown) := pow_two q11EdgeS004G016082P07AtanDown
  have hBridge10 : (q11EdgeS004G016082P07AtanDown ^ 2) = N3.frac (1994049447065936649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31526780076078939832909947326612834772767115087644235009568026118475481217172150347274958249 : Int) * (1994049447065936649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P07AtanP5 * (q11EdgeS004G016082P07AtanDown ^ 2)) = N3.frac (62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P07AtanP5 * (q11EdgeS004G016082P07AtanDown ^ 2)) = q11EdgeS004G016082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P07AtanDown ^ 2) 5 q11EdgeS004G016082P07AtanP5 q11EdgeS004G016082P07AtanP6 q11EdgeS004G016082P07AtanP5_exact hBridge19
def q11EdgeS004G016082P07AtanSeries : QI := ⟨((-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317 : Rat) / (5005 * 2 ^ 494)), ((-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G016082P07AtanShifted : QI := ⟨((15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259 : Rat) / (477313995361328125 * 2 ^ 494)), ((15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G016082P07AtanPositive : QI := ⟨((22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259 : Rat) / (477313995361328125 * 2 ^ 494)), ((22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G016082P07AtanValue : QI := ⟨((128152532189 : Rat) / 137438953472), ((512610128757 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_774f0fe68aae2fdb : q11EdgeS004G016082P07AtanSeries.lo = N3.frac (-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ac99618618de77e : q11EdgeS004G016082P07AtanSeries.hi = N3.frac (-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanSeries_exact : atser q11EdgeS004G016082P07AtanRatio = q11EdgeS004G016082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P07AtanRatio q11EdgeS004G016082P07AtanDown q11EdgeS004G016082P07AtanUp q11EdgeS004G016082P07AtanH0 q11EdgeS004G016082P07AtanP6 q11EdgeS004G016082P07AtanSeries
    q11EdgeS004G016082P07AtanDown_exact q11EdgeS004G016082P07AtanUp_exact q11EdgeS004G016082P07AtanH0_exact q11EdgeS004G016082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P07AtanDown = N3.frac (-1412108157) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G016082P07AtanUp = N3.frac (-5648432627) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P07AtanH0 = N3.frac (948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a4e49180e315f116
  have hBridge7 : q11EdgeS004G016082P07AtanP6 = N3.frac (62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bd665118d3f2c4e8
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1412108157 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412108156 rfl
  have hBridge11 : q11EdgeS004G016082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-1412108157 : Int) * (948102433694526363761518190358893122754151797533681473387398541653725057568163995722210548228907083347901360074074597 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-1338823180291592324519189039309671736132340058913524090810123901679129423227298961873046621225481595590650379391994862650187729 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanH0) = N3.frac (-1338823180291592324519189039309671736132340058913524090810123901679129423227298961873046621225481595590650379391994862650187729) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082P07AtanDown) = N3.frac (1412108157) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1412108157) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1412108157 : Int) * (62865958378474598134136963219486153407221995345609283379843764351126988383957763523907261303390035331553967601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (88773532623866473242511785917445378574891522337350903195601909025812232439831005815586508198047520644205557135085821357 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082P07AtanDown) * q11EdgeS004G016082P07AtanP6) = N3.frac (88773532623866473242511785917445378574891522337350903195601909025812232439831005815586508198047520644205557135085821357) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (88773532623866473242511785917445378574891522337350903195601909025812232439831005815586508198047520644205557135085821357 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (88773532623866473242511785917445378574891522337350903195601909025812232439831005815586508198047520644205557135085821357 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082P07AtanDown) * q11EdgeS004G016082P07AtanP6) / (13 : Rat)) = N3.frac (88773532623866473242511785917445378574891522337350903195601909025812232439831005815586508198047520644205557135085821357) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-1338823180291592324519189039309671736132340058913524090810123901679129423227298961873046621225481595590650379391994862650187729 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (88773532623866473242511785917445378574891522337350903195601909025812232439831005815586508198047520644205557135085821357 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanH0) - (((-q11EdgeS004G016082P07AtanDown) * q11EdgeS004G016082P07AtanP6) / (13 : Rat))) = N3.frac (-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-1338823180291592324519189039309671736132340058913524090810123901679129423227298961873046621225481595590650379391994862650187729 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (88773532623866473242511785917445378574891522337350903195601909025812232439831005815586508198047520644205557135085821357 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-1315062052324375628092294847328748763536667225600963715608205944484135276324431020838803987500388246936646242371410740380206038970219719834982121545427 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanH0) + (((-q11EdgeS004G016082P07AtanDown) * q11EdgeS004G016082P07AtanP6) / (13 : Rat))) = N3.frac (-1315062052324375628092294847328748763536667225600963715608205944484135276324431020838803987500388246936646242371410740380206038970219719834982121545427) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5648432627 : Int) * 274877906944 - (-1412108157 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G016082P07AtanUp - q11EdgeS004G016082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1315062052324375628092294847328748763536667225600963715608205944484135276324431020838803987500388246936646242371410740380206038970219719834982121545427 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanH0) + (((-q11EdgeS004G016082P07AtanDown) * q11EdgeS004G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P07AtanUp - q11EdgeS004G016082P07AtanDown)) = N3.frac (-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082P07AtanSeries.lo = N3.frac (-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_774f0fe68aae2fdb
  have hBridge53 : q11EdgeS004G016082P07AtanSeries.hi = N3.frac (-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ac99618618de77e
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanH0) - (((-q11EdgeS004G016082P07AtanDown) * q11EdgeS004G016082P07AtanP6) / (13 : Rat))) = q11EdgeS004G016082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082P07AtanDown * q11EdgeS004G016082P07AtanH0) + (((-q11EdgeS004G016082P07AtanDown) * q11EdgeS004G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P07AtanUp - q11EdgeS004G016082P07AtanDown)) = q11EdgeS004G016082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d42072807e4d3613 : q11EdgeS004G016082P07AtanShifted.lo = N3.frac (15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3921d1d8529187b : q11EdgeS004G016082P07AtanShifted.hi = N3.frac (15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanShifted_exact : atanS q11EdgeS004G016082P07AtanReduced = q11EdgeS004G016082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P07AtanReduced q11EdgeS004G016082P07AtanRatio q11EdgeS004G016082P07AtanIndex q11EdgeS004G016082P07AtanSeries q11EdgeS004G016082P07AtanShifted
    q11EdgeS004G016082P07AtanIndex_exact q11EdgeS004G016082P07AtanRatio_exact q11EdgeS004G016082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P07AtanSeries.lo = N3.frac (-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_774f0fe68aae2fdb
  have hBridge9 : q11EdgeS004G016082P07AtanSeries.hi = N3.frac (-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ac99618618de77e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-1315062052324375628092294847397104383657044409997697790764638885986801748524191216299417457450263665915316116849412351692702629866257998828998203990317 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G016082P07AtanSeries.lo) = N3.frac (15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-1315062052091554647925926048147989361393981613156805314952844223414768335722888644070320364700542729572013497050987289459286856854549916241304274935507 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G016082P07AtanSeries.hi) = N3.frac (15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P07AtanShifted.lo = N3.frac (15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d42072807e4d3613
  have hBridge21 : q11EdgeS004G016082P07AtanShifted.hi = N3.frac (15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a3921d1d8529187b
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G016082P07AtanSeries.lo) = q11EdgeS004G016082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G016082P07AtanSeries.hi) = q11EdgeS004G016082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_287d64bdc54fd2df : q11EdgeS004G016082P07AtanPositive.lo = N3.frac (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9340f4c0f7ead64 : q11EdgeS004G016082P07AtanPositive.hi = N3.frac (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P07AtanPositive_exact : atanP q11EdgeS004G016082P07AtanMagnitude = q11EdgeS004G016082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P07AtanMagnitude q11EdgeS004G016082P07AtanReduced q11EdgeS004G016082P07AtanShifted q11EdgeS004G016082P07AtanPositive
    q11EdgeS004G016082P07AtanReduced_exact q11EdgeS004G016082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P07AtanMagnitude = N3.frac (21266283602402639) (15779665429687500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt7 : (1 : Int) * 15779665429687500 < (21266283602402639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5486618172715138 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P07AtanShifted.lo = N3.frac (15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d42072807e4d3613
  have hBridge24 : q11EdgeS004G016082P07AtanShifted.hi = N3.frac (15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a3921d1d8529187b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (15584410145235160696806373255157041913546827325024415583725002300291916288319103069508823994812033274998713975951258041721414137051376734785312330544551377723876095901 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P07AtanShifted.hi) = N3.frac (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (15584410145212957157871440720545126039834150511674633277457980477593418996380668173754988311366419389963851614878970550326121262883803647210750579911252032361344092259 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P07AtanShifted.lo) = N3.frac (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P07AtanPositive.lo = N3.frac (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_287d64bdc54fd2df
  have hBridge46 : q11EdgeS004G016082P07AtanPositive.hi = N3.frac (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9340f4c0f7ead64
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P07AtanShifted.hi) = q11EdgeS004G016082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P07AtanShifted.lo) = q11EdgeS004G016082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P07AtanValue_exact : atanI q11EdgeS004G016082P07AtanArgument = q11EdgeS004G016082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P07AtanArgument q11EdgeS004G016082P07AtanMagnitude q11EdgeS004G016082P07AtanPositive q11EdgeS004G016082P07AtanValue
    q11EdgeS004G016082P07AtanMagnitude_exact q11EdgeS004G016082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P07AtanArgument = N3.frac (21266283602402639) (15779665429687500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt7 : (0 : Int) * 15779665429687500 ≤ (21266283602402639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21266283602402639 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P07AtanPositive.lo = N3.frac (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_287d64bdc54fd2df
  have hBridge10 : q11EdgeS004G016082P07AtanPositive.hi = N3.frac (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e9340f4c0f7ead64
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1025220257512 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8103320441422088288398517689050478143331945268652857212648960318535413529323777225089293874687479512184562789703498584430374355254695865115790914586115145920082345984 rfl
  have hInt13 : (22763517879527868669880514995659817320046836602444451449809217108194730049628314647684087358067251463645708492257103117726132026248852866622903980292013693195791452259 : Int) * 1099511627776 < ((1025220257512 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16309728768470944708577879397066392732092638643906799990554290592284876396915171101007787446926235043526271257581876646181683642049738303568556477413884854079917654015 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P07AtanPositive.lo) = N3.frac (1025220257512) 1099511627776 := root129_rdn_cert (1025220257512 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1025220257514 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8103320602476677150036600321468129072379551911058182256514789447084408262840429740948796893129367811829908521477403794506868241552928272026190776782676137781164507135 rfl
  have hInt17 : (22763517879550072208937512776321198358744395401224818110453361850456025627582765797992024491144060090311056259937459181899979070652852830350526020911835209401745192861 : Int) * 1099511627776 ≤ (1025220257514 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16309728607416355846939796764648741803045032001501474946688461463735881663398518585148284428484346743880925525807971436105189755751505896658156615217323862218835492864 rfl
  have hBridge18 : (rup q11EdgeS004G016082P07AtanPositive.hi) = N3.frac (1025220257514) 1099511627776 := root129_rup_cert (1025220257514 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P07AtanValue.lo = N3.frac (128152532189) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G016082P07AtanValue.hi = N3.frac (512610128757) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025220257512 : Int) * 137438953472 = (128152532189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P07AtanPositive.lo) = q11EdgeS004G016082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1025220257514 : Int) * 549755813888 = (512610128757 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P07AtanPositive.hi) = q11EdgeS004G016082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P07 : EV := ⟨⟨((-111335131787 : Rat) / 1099511627776), ((-55667565883 : Rat) / 549755813888)⟩, ⟨((225906267409 : Rat) / 1099511627776), ((56476566857 : Rat) / 274877906944)⟩, ⟨((128152532189 : Rat) / 137438953472), ((512610128757 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G016082P07AtU_exact : edge q11EdgeS004G016082P07U q11EdgeS004G016082Y = q11EdgeS004G016082P07 := by
  refine q11Edge082_exact q11EdgeS004G016082P07U q11EdgeS004G016082Y q11EdgeS004G016082P07LogArgument q11EdgeS004G016082P07AtanArgument q11EdgeS004G016082P07LogValue q11EdgeS004G016082P07AtanValue q11EdgeS004G016082P07
    q11EdgeS004G016082P07LogArgument_exact q11EdgeS004G016082P07AtanArgument_exact q11EdgeS004G016082P07LogValue_exact q11EdgeS004G016082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P07U = N3.frac (21266283602402639) (21562885464305000) := rfl
  have hBridge5 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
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
  have hInt17 : 0 < (21562885464305000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21562885464304999 rfl
  have hInt18 : (0 : Int) * 21562885464305000 ≤ (21266283602402639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21266283602402639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P07LogValue.lo = N3.frac (225906267409) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G016082P07LogValue.hi = N3.frac (56476566857) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (225906267409 : Int) * (1099511627776 : Int) = (225906267409 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.lo) = N3.frac (225906267409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (56476566857 : Int) * (274877906944 : Int) = (56476566857 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.hi) = N3.frac (56476566857) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P07AtanValue.lo = N3.frac (128152532189) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G016082P07AtanValue.hi = N3.frac (512610128757) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((225906267409 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-873605360367 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.lo) - (1 : Rat)) = N3.frac (-873605360367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21266283602402639 : Int) * (-873605360367 : Int) * (23708643296405440094535680000 : Int) = (-18578339350143780390626808513 : Int) * 21562885464305000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.lo) - (1 : Rat))) = N3.frac (-18578339350143780390626808513) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1185432164820272004726784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (128152532189 : Int) * (1185432164820272004726784 : Int) = (808881632763871143984375 : Int) * 8625154185722 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P07AtanValue.lo) = N3.frac (808881632763871143984375) (1185432164820272004726784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1185432164820272004726784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-18578339350143780390626808513 : Int) * 1185432164820272004726784 + (808881632763871143984375 : Int) * 23708643296405440094535680000) * (23708643296405440094535680000 : Int) = (-2400706694866357510939308513 : Int) * 23708643296405440094535680000 * 1185432164820272004726784 := rfl
  have hBridge57 : ((q11EdgeS004G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P07AtanValue.lo)) = N3.frac (-2400706694866357510939308513) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((56476566857 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-218401340087 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.hi) - (1 : Rat)) = N3.frac (-218401340087) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (21266283602402639 : Int) * (-218401340087 : Int) * (5927160824101360023633920000 : Int) = (-4644584837434930250545289593 : Int) * 21562885464305000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.hi) - (1 : Rat))) = N3.frac (-4644584837434930250545289593) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (512610128757 : Int) * (4741728659281088018907136 : Int) = (3235526531061796442109375 : Int) * 8625154185722 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P07AtanValue.hi) = N3.frac (3235526531061796442109375) (4741728659281088018907136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4741728659281088018907136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5927160824101360023633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4644584837434930250545289593 : Int) * 4741728659281088018907136 + (3235526531061796442109375 : Int) * 5927160824101360023633920000) * (5927160824101360023633920000 : Int) = (-600176673607684697908570843 : Int) * 5927160824101360023633920000 * 4741728659281088018907136 := rfl
  have hBridge77 : ((q11EdgeS004G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P07AtanValue.hi)) = N3.frac (-600176673607684697908570843) (5927160824101360023633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23708643296405440094535680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-111335131787 : Int) * 23708643296405440094535680000 ≤ (-2400706694866357510939308513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11024086676020841501176102912 rfl
  have hInt80 : (-2400706694866357510939308513 : Int) * 1099511627776 < ((-111335131787 : Int)+1) * 23708643296405440094535680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12684556620384598593359577087 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P07AtanValue.lo))) = N3.frac (-111335131787) 1099511627776 := root129_rdn_cert (-111335131787 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5927160824101360023633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-111335131766 : Int)-1) * 5927160824101360023633920000 < (-600176673607684697908570843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3954766975169166961994104831 rfl
  have hInt84 : (-600176673607684697908570843 : Int) * 1099511627776 ≤ (-111335131766 : Int) * 5927160824101360023633920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1972393848932193061639815168 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P07AtanValue.hi))) = N3.frac (-111335131766) 1099511627776 := root129_rup_cert (-111335131766 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P07.g.lo = N3.frac (-111335131787) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-111335131787 : Int) * 1099511627776 = (-111335131787 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P07AtanValue.lo))) = q11EdgeS004G016082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P07.g.hi = N3.frac (-55667565883) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-111335131766 : Int) * 549755813888 = (-55667565883 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P07AtanValue.hi))) = q11EdgeS004G016082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P07.l.lo = N3.frac (225906267409) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (225906267409 : Int) * 1099511627776 = (225906267409 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.lo) = q11EdgeS004G016082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P07.l.hi = N3.frac (56476566857) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (56476566857 : Int) * 274877906944 = (56476566857 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P07LogValue.hi) = q11EdgeS004G016082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P07.a.lo = N3.frac (128152532189) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (128152532189 : Int) * 137438953472 = (128152532189 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G016082P07AtanValue.lo = q11EdgeS004G016082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P07.a.hi = N3.frac (512610128757) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (512610128757 : Int) * 549755813888 = (512610128757 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G016082P07AtanValue.hi = q11EdgeS004G016082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P07_exact : edge (q11EdgeS004G016082X - pinnedEdge 7) q11EdgeS004G016082Y = q11EdgeS004G016082P07 := by
  rw [q11EdgeS004G016082P07U_exact]
  exact q11EdgeS004G016082P07AtU_exact

end Li2Lean.P0.Q11Data
end
