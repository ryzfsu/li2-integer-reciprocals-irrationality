/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082E0U : Rat := ((12025971800451464810849 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082E0LogArgument : Rat := ((145676343992007287760231136591834923348100801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082E0AtanArgument : Rat := ((255871740435137549167 : Rat) / 21826367850000000000)
theorem q11EdgeS002G036082E0U_exact : q11EdgeS002G036082X = q11EdgeS002G036082E0U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082E0U = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025971800451464810849 : Int) * 5040134484344442005000 = (12025971800451464810849 : Int) * 5040134484344442005000 := rfl
  have hBridge6 : q11EdgeS002G036082X = q11EdgeS002G036082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G036082E0LogArgument_exact : q11EdgeS002G036082E0U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082E0LogArgument := by
  have hBridge1 : q11EdgeS002G036082E0U = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025971800451464810849 : Int) * (12025971800451464810849 : Int) * (25402955620278014310395841134808420025000000 : Int) = (144623997745253846168128636591834923348100801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082E0U * q11EdgeS002G036082E0U) = N3.frac (144623997745253846168128636591834923348100801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0U ^ 2) = (q11EdgeS002G036082E0U * q11EdgeS002G036082E0U) := pow_two q11EdgeS002G036082E0U
  have hBridge8 : (q11EdgeS002G036082E0U ^ 2) = N3.frac (144623997745253846168128636591834923348100801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144623997745253846168128636591834923348100801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (145676343992007287760231136591834923348100801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082E0U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (145676343992007287760231136591834923348100801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082E0LogArgument = N3.frac (145676343992007287760231136591834923348100801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145676343992007287760231136591834923348100801 : Int) * 25402955620278014310395841134808420025000000 = (145676343992007287760231136591834923348100801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082E0U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082E0AtanArgument_exact : q11EdgeS002G036082E0U / q11EdgeS002G036082Y = q11EdgeS002G036082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G036082E0U = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21826367850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12025971800451464810849 : Int) * 1008026896868888401 * (21826367850000000000 : Int) = (255871740435137549167 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082E0U / q11EdgeS002G036082Y) = N3.frac (255871740435137549167) (21826367850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082E0AtanArgument = N3.frac (255871740435137549167) (21826367850000000000) := rfl
  have hInt10 : (21826367850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21826367850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255871740435137549167 : Int) * 21826367850000000000 = (255871740435137549167 : Int) * 21826367850000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082E0U / q11EdgeS002G036082Y) = q11EdgeS002G036082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082E0LogK : Int := 3
def q11EdgeS002G036082E0LogDown : Rat := ((788160423659 : Rat) / 1099511627776)
def q11EdgeS002G036082E0LogUp : Rat := ((197040105915 : Rat) / 274877906944)
def q11EdgeS002G036082E0LogY : Rat := ((-311351204117 : Rat) / 1887672051435)
theorem q11EdgeS002G036082E0LogK_exact : logRed q11EdgeS002G036082E0LogArgument = q11EdgeS002G036082E0LogK := by
  have hBridge1 : q11EdgeS002G036082E0LogArgument = N3.frac (145676343992007287760231136591834923348100801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-976476850297517790823630612789243674460799 : Int) * 145676343992007287760231136591834923348100801 + (5599725467796420208625467308985013565838575 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082E0LogArgument.num = (145676343992007287760231136591834923348100801 : Int) ∧ q11EdgeS002G036082E0LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (-976476850297517790823630612789243674460799) (5599725467796420208625467308985013565838575) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145676343992007287760231136591834923348100801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145676343992007287760231136591834923348100801 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145676343992007287760231136591834923348100801 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145676343992007287760231136591834923348100801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (145676343992007287760231136591834923348100801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082E0LogArgument / pow2z (2 : Int)) = N3.frac (145676343992007287760231136591834923348100801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101611822481112057241583364539233680100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101611822481112057241583364539233680099999999 rfl
  have hInt41 : (4 : Int) * 101611822481112057241583364539233680100000000 < (145676343992007287760231136591834923348100801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30581742051573634314359951618570049644302402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G036082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G036082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145676343992007287760231136591834923348100801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G036082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G036082E0LogDown_exact : rdn (q11EdgeS002G036082E0LogArgument / pow2z q11EdgeS002G036082E0LogK) = q11EdgeS002G036082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G036082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogArgument = N3.frac (145676343992007287760231136591834923348100801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203223644962224114483166729078467360200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145676343992007287760231136591834923348100801 : Int) * 1 * (203223644962224114483166729078467360200000000 : Int) = (145676343992007287760231136591834923348100801 : Int) * 25402955620278014310395841134808420025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E0LogArgument / pow2z q11EdgeS002G036082E0LogK) = N3.frac (145676343992007287760231136591834923348100801) (203223644962224114483166729078467360200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203223644962224114483166729078467360200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788160423659 : Int) * 203223644962224114483166729078467360200000000 ≤ (145676343992007287760231136591834923348100801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155691776947771177668904211519144613839448576 rfl
  have hInt18 : (145676343992007287760231136591834923348100801 : Int) * 1099511627776 < ((788160423659 : Int)+1) * 203223644962224114483166729078467360200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47531868014452936814262517559322746360551423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082E0LogArgument / pow2z q11EdgeS002G036082E0LogK)) = N3.frac (788160423659) 1099511627776 := root129_rdn_cert (788160423659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082E0LogDown = N3.frac (788160423659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788160423659 : Int) * 1099511627776 = (788160423659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082E0LogArgument / pow2z q11EdgeS002G036082E0LogK)) = q11EdgeS002G036082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082E0LogUp_exact : rup (q11EdgeS002G036082E0LogArgument / pow2z q11EdgeS002G036082E0LogK) = q11EdgeS002G036082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G036082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogArgument = N3.frac (145676343992007287760231136591834923348100801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203223644962224114483166729078467360200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145676343992007287760231136591834923348100801 : Int) * 1 * (203223644962224114483166729078467360200000000 : Int) = (145676343992007287760231136591834923348100801 : Int) * 25402955620278014310395841134808420025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E0LogArgument / pow2z q11EdgeS002G036082E0LogK) = N3.frac (145676343992007287760231136591834923348100801) (203223644962224114483166729078467360200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203223644962224114483166729078467360200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788160423660 : Int)-1) * 203223644962224114483166729078467360200000000 < (145676343992007287760231136591834923348100801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155691776947771177668904211519144613839448575 rfl
  have hInt18 : (145676343992007287760231136591834923348100801 : Int) * 1099511627776 ≤ (788160423660 : Int) * 203223644962224114483166729078467360200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47531868014452936814262517559322746360551424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082E0LogArgument / pow2z q11EdgeS002G036082E0LogK)) = N3.frac (788160423660) 1099511627776 := root129_rup_cert (788160423660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082E0LogUp = N3.frac (197040105915) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788160423660 : Int) * 274877906944 = (197040105915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082E0LogArgument / pow2z q11EdgeS002G036082E0LogK)) = q11EdgeS002G036082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082E0LogY_exact : logCoordinate q11EdgeS002G036082E0LogDown = q11EdgeS002G036082E0LogY := by
  have hBridge1 : q11EdgeS002G036082E0LogDown = N3.frac (788160423659) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((788160423659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-311351204117 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082E0LogDown - (1 : Rat)) = N3.frac (-311351204117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((788160423659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1887672051435 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082E0LogDown + (1 : Rat)) = N3.frac (1887672051435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-311351204117 : Int) * 1099511627776 * (1887672051435 : Int) = (-311351204117 : Int) * 1099511627776 * (1887672051435 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082E0LogDown - (1 : Rat)) / (q11EdgeS002G036082E0LogDown + (1 : Rat))) = N3.frac (-311351204117) (1887672051435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082E0LogDown = ((q11EdgeS002G036082E0LogDown - (1 : Rat)) / (q11EdgeS002G036082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082E0LogDown = N3.frac (-311351204117) (1887672051435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt23 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-311351204117 : Int) * 1887672051435 = (-311351204117 : Int) * 1887672051435 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082E0LogDown = q11EdgeS002G036082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082E0LogH0 : Rat := ((14880600807873359269883460731289446352138859541509308039832410414563075288150653644670258666734888379006339140213484531694356 : Rat) / 14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375)
def q11EdgeS002G036082E0LogH1 : Rat := ((1402267199207248309350663151548809873644045436049339552980844022262440785358324141521933342338021029 : Rat) / 4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375)
def q11EdgeS002G036082E0LogH2 : Rat := ((236862373997659150500152032560606377903482680246006645561164391563755531936 : Rat) / 1161258070073973899705312861239112441551505124827107309278885878814294234375)
def q11EdgeS002G036082E0LogH3 : Rat := ((47563238347622896245914691109165597560172153112749 : Rat) / 325893466292604933288412567770813594382371886749375)
def q11EdgeS002G036082E0LogH4 : Rat := ((1484030357859369863736988 : Rat) / 13065454503819011380383825)
def q11EdgeS002G036082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082E0LogP1 : Rat := ((96939572305105797749689 : Rat) / 3563305773768821285559225)
def q11EdgeS002G036082E0LogP2 : Rat := ((9397280678696834990236377406690129256299596721 : Rat) / 12697148037374218180068022120940789391520982600625)
def q11EdgeS002G036082E0LogP3 : Rat := ((910968369823905519859675320440119740786665770326765452365280003169769 : Rat) / 45243820911973009079427773814510874346162537330926258803073475797959515625)
def q11EdgeS002G036082E0LogP4 : Rat := ((88308884154208847663490835116827531382803578676108938275458029633912805912417297347233951841 : Rat) / 161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625)
def q11EdgeS002G036082E0LogP5 : Rat := ((8560625460650140239366762005653466736575579838922440243066374062145685588763241944870443930723163904858396398727449 : Rat) / 574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625)
def q11EdgeS002G036082E0LogP6 : Rat := ((829863370819623896952151376717018328714721370969193460126602894583869248136550519415148491342154107057903617032351480756882450687435513361 : Rat) / 2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625)
theorem q11EdgeS002G036082E0LogH6_exact : hsum (q11EdgeS002G036082E0LogY ^ 2) 6 0 = q11EdgeS002G036082E0LogH6 := by
  have hBridge1 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt2 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge6 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge8 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082E0LogH5_exact : hsum (q11EdgeS002G036082E0LogY ^ 2) 5 1 = q11EdgeS002G036082E0LogH5 := by
  have hBridge1 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt2 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge6 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge8 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96939572305105797749689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3563305773768821285559225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH6)) = q11EdgeS002G036082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 5 0 q11EdgeS002G036082E0LogH6 q11EdgeS002G036082E0LogH5 q11EdgeS002G036082E0LogH6_exact hBridge32
theorem q11EdgeS002G036082E0LogH4_exact : hsum (q11EdgeS002G036082E0LogY ^ 2) 4 2 = q11EdgeS002G036082E0LogH4 := by
  have hBridge1 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt2 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge6 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge8 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogH4 = N3.frac (1484030357859369863736988) (13065454503819011380383825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39196363511457034141151475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96939572305105797749689 : Int) * (1 : Int) * (39196363511457034141151475 : Int) = (96939572305105797749689 : Int) * 3563305773768821285559225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH5) = N3.frac (96939572305105797749689) (39196363511457034141151475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39196363511457034141151475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13065454503819011380383825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39196363511457034141151475 + (96939572305105797749689 : Int) * 9) * (13065454503819011380383825 : Int) = (1484030357859369863736988 : Int) * 9 * 39196363511457034141151475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH5)) = N3.frac (1484030357859369863736988) (13065454503819011380383825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13065454503819011380383825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13065454503819011380383825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1484030357859369863736988 : Int) * 13065454503819011380383825 = (1484030357859369863736988 : Int) * 13065454503819011380383825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH5)) = q11EdgeS002G036082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 4 1 q11EdgeS002G036082E0LogH5 q11EdgeS002G036082E0LogH4 q11EdgeS002G036082E0LogH5_exact hBridge32
theorem q11EdgeS002G036082E0LogH3_exact : hsum (q11EdgeS002G036082E0LogY ^ 2) 3 3 = q11EdgeS002G036082E0LogH3 := by
  have hBridge1 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt2 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge6 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge8 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogH3 = N3.frac (47563238347622896245914691109165597560172153112749) (325893466292604933288412567770813594382371886749375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E0LogH4 = N3.frac (1484030357859369863736988) (13065454503819011380383825) := rfl
  have hInt19 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13065454503819011380383825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46556209470372133326916081110116227768910269535625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96939572305105797749689 : Int) * (1484030357859369863736988 : Int) * (46556209470372133326916081110116227768910269535625 : Int) = (143861268178680416999801428435624255894554796732 : Int) * 3563305773768821285559225 * 13065454503819011380383825 := rfl
  have hBridge23 : ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH4) = N3.frac (143861268178680416999801428435624255894554796732) (46556209470372133326916081110116227768910269535625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46556209470372133326916081110116227768910269535625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (325893466292604933288412567770813594382371886749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46556209470372133326916081110116227768910269535625 + (143861268178680416999801428435624255894554796732 : Int) * 7) * (325893466292604933288412567770813594382371886749375 : Int) = (47563238347622896245914691109165597560172153112749 : Int) * 7 * 46556209470372133326916081110116227768910269535625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH4)) = N3.frac (47563238347622896245914691109165597560172153112749) (325893466292604933288412567770813594382371886749375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325893466292604933288412567770813594382371886749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325893466292604933288412567770813594382371886749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47563238347622896245914691109165597560172153112749 : Int) * 325893466292604933288412567770813594382371886749375 = (47563238347622896245914691109165597560172153112749 : Int) * 325893466292604933288412567770813594382371886749375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH4)) = q11EdgeS002G036082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 3 2 q11EdgeS002G036082E0LogH4 q11EdgeS002G036082E0LogH3 q11EdgeS002G036082E0LogH4_exact hBridge32
theorem q11EdgeS002G036082E0LogH2_exact : hsum (q11EdgeS002G036082E0LogY ^ 2) 2 4 = q11EdgeS002G036082E0LogH2 := by
  have hBridge1 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt2 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge6 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge8 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogH2 = N3.frac (236862373997659150500152032560606377903482680246006645561164391563755531936) (1161258070073973899705312861239112441551505124827107309278885878814294234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E0LogH3 = N3.frac (47563238347622896245914691109165597560172153112749) (325893466292604933288412567770813594382371886749375) := rfl
  have hInt19 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (325893466292604933288412567770813594382371886749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1161258070073973899705312861239112441551505124827107309278885878814294234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96939572305105797749689 : Int) * (47563238347622896245914691109165597560172153112749 : Int) * (1161258070073973899705312861239112441551505124827107309278885878814294234375 : Int) = (4610759982864370559089460312783889593181655280585183705387215800896685061 : Int) * 3563305773768821285559225 * 325893466292604933288412567770813594382371886749375 := rfl
  have hBridge23 : ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH3) = N3.frac (4610759982864370559089460312783889593181655280585183705387215800896685061) (1161258070073973899705312861239112441551505124827107309278885878814294234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1161258070073973899705312861239112441551505124827107309278885878814294234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1161258070073973899705312861239112441551505124827107309278885878814294234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1161258070073973899705312861239112441551505124827107309278885878814294234375 + (4610759982864370559089460312783889593181655280585183705387215800896685061 : Int) * 5) * (1161258070073973899705312861239112441551505124827107309278885878814294234375 : Int) = (236862373997659150500152032560606377903482680246006645561164391563755531936 : Int) * 5 * 1161258070073973899705312861239112441551505124827107309278885878814294234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH3)) = N3.frac (236862373997659150500152032560606377903482680246006645561164391563755531936) (1161258070073973899705312861239112441551505124827107309278885878814294234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1161258070073973899705312861239112441551505124827107309278885878814294234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1161258070073973899705312861239112441551505124827107309278885878814294234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236862373997659150500152032560606377903482680246006645561164391563755531936 : Int) * 1161258070073973899705312861239112441551505124827107309278885878814294234375 = (236862373997659150500152032560606377903482680246006645561164391563755531936 : Int) * 1161258070073973899705312861239112441551505124827107309278885878814294234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH3)) = q11EdgeS002G036082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 2 3 q11EdgeS002G036082E0LogH3 q11EdgeS002G036082E0LogH2 q11EdgeS002G036082E0LogH3_exact hBridge32
theorem q11EdgeS002G036082E0LogH1_exact : hsum (q11EdgeS002G036082E0LogY ^ 2) 1 5 = q11EdgeS002G036082E0LogH1 := by
  have hBridge1 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt2 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge6 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge8 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogH1 = N3.frac (1402267199207248309350663151548809873644045436049339552980844022262440785358324141521933342338021029) (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E0LogH2 = N3.frac (236862373997659150500152032560606377903482680246006645561164391563755531936) (1161258070073973899705312861239112441551505124827107309278885878814294234375) := rfl
  have hInt19 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1161258070073973899705312861239112441551505124827107309278885878814294234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96939572305105797749689 : Int) * (236862373997659150500152032560606377903482680246006645561164391563755531936 : Int) * (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 : Int) = (22961337230505090626809311518978171729316105204314446006093016672014922018691650823532553973567904 : Int) * 3563305773768821285559225 * 1161258070073973899705312861239112441551505124827107309278885878814294234375 := rfl
  have hBridge23 : ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH2) = N3.frac (22961337230505090626809311518978171729316105204314446006093016672014922018691650823532553973567904) (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 + (22961337230505090626809311518978171729316105204314446006093016672014922018691650823532553973567904 : Int) * 3) * (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 : Int) = (1402267199207248309350663151548809873644045436049339552980844022262440785358324141521933342338021029 : Int) * 3 * 4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH2)) = N3.frac (1402267199207248309350663151548809873644045436049339552980844022262440785358324141521933342338021029) (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1402267199207248309350663151548809873644045436049339552980844022262440785358324141521933342338021029 : Int) * 4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 = (1402267199207248309350663151548809873644045436049339552980844022262440785358324141521933342338021029 : Int) * 4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH2)) = q11EdgeS002G036082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 1 4 q11EdgeS002G036082E0LogH2 q11EdgeS002G036082E0LogH1 q11EdgeS002G036082E0LogH2_exact hBridge32
theorem q11EdgeS002G036082E0LogH0_exact : hsum (q11EdgeS002G036082E0LogY ^ 2) 0 6 = q11EdgeS002G036082E0LogH0 := by
  have hBridge1 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt2 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge6 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge8 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082E0LogH0 = N3.frac (14880600807873359269883460731289446352138859541509308039832410414563075288150653644670258666734888379006339140213484531694356) (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082E0LogH1 = N3.frac (1402267199207248309350663151548809873644045436049339552980844022262440785358324141521933342338021029) (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375) := rfl
  have hInt19 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96939572305105797749689 : Int) * (1402267199207248309350663151548809873644045436049339552980844022262440785358324141521933342338021029 : Int) * (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 : Int) = (135935182548629242878526441735132177381048573240287849581011398259116942687703522104368034536664170606612022939853760209981 : Int) * 3563305773768821285559225 * 4137917585930229656171561520089495105744187992535075320924253016771277590018897472095202365093359375 := rfl
  have hBridge23 : ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH1) = N3.frac (135935182548629242878526441735132177381048573240287849581011398259116942687703522104368034536664170606612022939853760209981) (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 + (135935182548629242878526441735132177381048573240287849581011398259116942687703522104368034536664170606612022939853760209981 : Int) * 1) * (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 : Int) = (14880600807873359269883460731289446352138859541509308039832410414563075288150653644670258666734888379006339140213484531694356 : Int) * 1 * 14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH1)) = N3.frac (14880600807873359269883460731289446352138859541509308039832410414563075288150653644670258666734888379006339140213484531694356) (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14880600807873359269883460731289446352138859541509308039832410414563075288150653644670258666734888379006339140213484531694356 : Int) * 14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 = (14880600807873359269883460731289446352138859541509308039832410414563075288150653644670258666734888379006339140213484531694356 : Int) * 14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082E0LogY ^ 2) * q11EdgeS002G036082E0LogH1)) = q11EdgeS002G036082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 0 5 q11EdgeS002G036082E0LogH1 q11EdgeS002G036082E0LogH0 q11EdgeS002G036082E0LogH1_exact hBridge32
theorem q11EdgeS002G036082E0LogP0_exact : (q11EdgeS002G036082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082E0LogP0 := by
  have hBridge1 : q11EdgeS002G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082E0LogP1_exact : (q11EdgeS002G036082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082E0LogP1 := by
  have hBridge1 : q11EdgeS002G036082E0LogP1 = N3.frac (96939572305105797749689) (3563305773768821285559225) := rfl
  have hBridge2 : q11EdgeS002G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt4 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge8 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge10 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96939572305105797749689 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1 * 3563305773768821285559225 := rfl
  have hBridge15 : (q11EdgeS002G036082E0LogP0 * (q11EdgeS002G036082E0LogY ^ 2)) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96939572305105797749689 : Int) * 3563305773768821285559225 = (96939572305105797749689 : Int) * 3563305773768821285559225 := rfl
  have hBridge19 : (q11EdgeS002G036082E0LogP0 * (q11EdgeS002G036082E0LogY ^ 2)) = q11EdgeS002G036082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 0 q11EdgeS002G036082E0LogP0 q11EdgeS002G036082E0LogP1 q11EdgeS002G036082E0LogP0_exact hBridge19
theorem q11EdgeS002G036082E0LogP2_exact : (q11EdgeS002G036082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082E0LogP2 := by
  have hBridge1 : q11EdgeS002G036082E0LogP2 = N3.frac (9397280678696834990236377406690129256299596721) (12697148037374218180068022120940789391520982600625) := rfl
  have hBridge2 : q11EdgeS002G036082E0LogP1 = N3.frac (96939572305105797749689) (3563305773768821285559225) := rfl
  have hBridge3 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt4 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge8 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge10 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge9.trans hBridge8
  have hInt11 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12697148037374218180068022120940789391520982600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96939572305105797749689 : Int) * (96939572305105797749689 : Int) * (12697148037374218180068022120940789391520982600625 : Int) = (9397280678696834990236377406690129256299596721 : Int) * 3563305773768821285559225 * 3563305773768821285559225 := rfl
  have hBridge15 : (q11EdgeS002G036082E0LogP1 * (q11EdgeS002G036082E0LogY ^ 2)) = N3.frac (9397280678696834990236377406690129256299596721) (12697148037374218180068022120940789391520982600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12697148037374218180068022120940789391520982600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12697148037374218180068022120940789391520982600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9397280678696834990236377406690129256299596721 : Int) * 12697148037374218180068022120940789391520982600625 = (9397280678696834990236377406690129256299596721 : Int) * 12697148037374218180068022120940789391520982600625 := rfl
  have hBridge19 : (q11EdgeS002G036082E0LogP1 * (q11EdgeS002G036082E0LogY ^ 2)) = q11EdgeS002G036082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 1 q11EdgeS002G036082E0LogP1 q11EdgeS002G036082E0LogP2 q11EdgeS002G036082E0LogP1_exact hBridge19
theorem q11EdgeS002G036082E0LogP3_exact : (q11EdgeS002G036082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082E0LogP3 := by
  have hBridge1 : q11EdgeS002G036082E0LogP3 = N3.frac (910968369823905519859675320440119740786665770326765452365280003169769) (45243820911973009079427773814510874346162537330926258803073475797959515625) := rfl
  have hBridge2 : q11EdgeS002G036082E0LogP2 = N3.frac (9397280678696834990236377406690129256299596721) (12697148037374218180068022120940789391520982600625) := rfl
  have hBridge3 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt4 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge8 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge10 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge9.trans hBridge8
  have hInt11 : (12697148037374218180068022120940789391520982600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45243820911973009079427773814510874346162537330926258803073475797959515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9397280678696834990236377406690129256299596721 : Int) * (96939572305105797749689 : Int) * (45243820911973009079427773814510874346162537330926258803073475797959515625 : Int) = (910968369823905519859675320440119740786665770326765452365280003169769 : Int) * 12697148037374218180068022120940789391520982600625 * 3563305773768821285559225 := rfl
  have hBridge15 : (q11EdgeS002G036082E0LogP2 * (q11EdgeS002G036082E0LogY ^ 2)) = N3.frac (910968369823905519859675320440119740786665770326765452365280003169769) (45243820911973009079427773814510874346162537330926258803073475797959515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45243820911973009079427773814510874346162537330926258803073475797959515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45243820911973009079427773814510874346162537330926258803073475797959515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (910968369823905519859675320440119740786665770326765452365280003169769 : Int) * 45243820911973009079427773814510874346162537330926258803073475797959515625 = (910968369823905519859675320440119740786665770326765452365280003169769 : Int) * 45243820911973009079427773814510874346162537330926258803073475797959515625 := rfl
  have hBridge19 : (q11EdgeS002G036082E0LogP2 * (q11EdgeS002G036082E0LogY ^ 2)) = q11EdgeS002G036082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 2 q11EdgeS002G036082E0LogP2 q11EdgeS002G036082E0LogP3 q11EdgeS002G036082E0LogP2_exact hBridge19
theorem q11EdgeS002G036082E0LogP4_exact : (q11EdgeS002G036082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082E0LogP4 := by
  have hBridge1 : q11EdgeS002G036082E0LogP4 = N3.frac (88308884154208847663490835116827531382803578676108938275458029633912805912417297347233951841) (161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625) := rfl
  have hBridge2 : q11EdgeS002G036082E0LogP3 = N3.frac (910968369823905519859675320440119740786665770326765452365280003169769) (45243820911973009079427773814510874346162537330926258803073475797959515625) := rfl
  have hBridge3 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt4 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge8 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge10 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge9.trans hBridge8
  have hInt11 : (45243820911973009079427773814510874346162537330926258803073475797959515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (910968369823905519859675320440119740786665770326765452365280003169769 : Int) * (96939572305105797749689 : Int) * (161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625 : Int) = (88308884154208847663490835116827531382803578676108938275458029633912805912417297347233951841 : Int) * 45243820911973009079427773814510874346162537330926258803073475797959515625 * 3563305773768821285559225 := rfl
  have hBridge15 : (q11EdgeS002G036082E0LogP3 * (q11EdgeS002G036082E0LogY ^ 2)) = N3.frac (88308884154208847663490835116827531382803578676108938275458029633912805912417297347233951841) (161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88308884154208847663490835116827531382803578676108938275458029633912805912417297347233951841 : Int) * 161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625 = (88308884154208847663490835116827531382803578676108938275458029633912805912417297347233951841 : Int) * 161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625 := rfl
  have hBridge19 : (q11EdgeS002G036082E0LogP3 * (q11EdgeS002G036082E0LogY ^ 2)) = q11EdgeS002G036082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 3 q11EdgeS002G036082E0LogP3 q11EdgeS002G036082E0LogP4 q11EdgeS002G036082E0LogP3_exact hBridge19
theorem q11EdgeS002G036082E0LogP5_exact : (q11EdgeS002G036082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082E0LogP5 := by
  have hBridge1 : q11EdgeS002G036082E0LogP5 = N3.frac (8560625460650140239366762005653466736575579838922440243066374062145685588763241944870443930723163904858396398727449) (574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625) := rfl
  have hBridge2 : q11EdgeS002G036082E0LogP4 = N3.frac (88308884154208847663490835116827531382803578676108938275458029633912805912417297347233951841) (161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625) := rfl
  have hBridge3 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt4 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge8 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge10 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge9.trans hBridge8
  have hInt11 : (161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88308884154208847663490835116827531382803578676108938275458029633912805912417297347233951841 : Int) * (96939572305105797749689 : Int) * (574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625 : Int) = (8560625460650140239366762005653466736575579838922440243066374062145685588763241944870443930723163904858396398727449 : Int) * 161217568282995960630060838445045263860163168540327609906139727926153672338398602808903988250390625 * 3563305773768821285559225 := rfl
  have hBridge15 : (q11EdgeS002G036082E0LogP4 * (q11EdgeS002G036082E0LogY ^ 2)) = N3.frac (8560625460650140239366762005653466736575579838922440243066374062145685588763241944870443930723163904858396398727449) (574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8560625460650140239366762005653466736575579838922440243066374062145685588763241944870443930723163904858396398727449 : Int) * 574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625 = (8560625460650140239366762005653466736575579838922440243066374062145685588763241944870443930723163904858396398727449 : Int) * 574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625 := rfl
  have hBridge19 : (q11EdgeS002G036082E0LogP4 * (q11EdgeS002G036082E0LogY ^ 2)) = q11EdgeS002G036082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 4 q11EdgeS002G036082E0LogP4 q11EdgeS002G036082E0LogP5 q11EdgeS002G036082E0LogP4_exact hBridge19
theorem q11EdgeS002G036082E0LogP6_exact : (q11EdgeS002G036082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082E0LogP6 := by
  have hBridge1 : q11EdgeS002G036082E0LogP6 = N3.frac (829863370819623896952151376717018328714721370969193460126602894583869248136550519415148491342154107057903617032351480756882450687435513361) (2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625) := rfl
  have hBridge2 : q11EdgeS002G036082E0LogP5 = N3.frac (8560625460650140239366762005653466736575579838922440243066374062145685588763241944870443930723163904858396398727449) (574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625) := rfl
  have hBridge3 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hInt4 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge8 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge10 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge9.trans hBridge8
  have hInt11 : (574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8560625460650140239366762005653466736575579838922440243066374062145685588763241944870443930723163904858396398727449 : Int) * (96939572305105797749689 : Int) * (2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625 : Int) = (829863370819623896952151376717018328714721370969193460126602894583869248136550519415148491342154107057903617032351480756882450687435513361 : Int) * 574467491895768702350841595696921331484070557205286500918885675959894480992062991788281453202528215911677679893777822265625 * 3563305773768821285559225 := rfl
  have hBridge15 : (q11EdgeS002G036082E0LogP5 * (q11EdgeS002G036082E0LogY ^ 2)) = N3.frac (829863370819623896952151376717018328714721370969193460126602894583869248136550519415148491342154107057903617032351480756882450687435513361) (2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (829863370819623896952151376717018328714721370969193460126602894583869248136550519415148491342154107057903617032351480756882450687435513361 : Int) * 2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625 = (829863370819623896952151376717018328714721370969193460126602894583869248136550519415148491342154107057903617032351480756882450687435513361 : Int) * 2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625 := rfl
  have hBridge19 : (q11EdgeS002G036082E0LogP5 * (q11EdgeS002G036082E0LogY ^ 2)) = q11EdgeS002G036082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0LogY ^ 2) 5 q11EdgeS002G036082E0LogP5 q11EdgeS002G036082E0LogP6 q11EdgeS002G036082E0LogP5_exact hBridge19
def q11EdgeS002G036082E0LogPositive : QI := ⟨((1920321036679 : Rat) / 1099511627776), ((1920321036983 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082E0LogPositive_exact : logPos q11EdgeS002G036082E0LogArgument q11EdgeS002G036082E0LogK = q11EdgeS002G036082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082E0LogArgument q11EdgeS002G036082E0LogK q11EdgeS002G036082E0LogDown q11EdgeS002G036082E0LogUp q11EdgeS002G036082E0LogY q11EdgeS002G036082E0LogH0 q11EdgeS002G036082E0LogP6 q11EdgeS002G036082E0LogPositive
    q11EdgeS002G036082E0LogDown_exact q11EdgeS002G036082E0LogUp_exact q11EdgeS002G036082E0LogY_exact q11EdgeS002G036082E0LogH0_exact q11EdgeS002G036082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E0LogDown = N3.frac (788160423659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082E0LogUp = N3.frac (197040105915) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G036082E0LogY = N3.frac (-311351204117) (1887672051435) := rfl
  have hBridge7 : q11EdgeS002G036082E0LogH0 = N3.frac (14880600807873359269883460731289446352138859541509308039832410414563075288150653644670258666734888379006339140213484531694356) (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375) := rfl
  have hBridge8 : q11EdgeS002G036082E0LogP6 = N3.frac (829863370819623896952151376717018328714721370969193460126602894583869248136550519415148491342154107057903617032351480756882450687435513361) (2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (788160423659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788160423658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1887672051435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887672051434 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-311351204117 : Int) * 1 < (0 : Int) * 1887672051435 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311351204116 rfl
  have hBridge16 : q11EdgeS002G036082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082E0LogY) = N3.frac (311351204117) (1887672051435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-311351204117) (1887672051435))
  have hInt18 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-311351204117 : Int) * (14880600807873359269883460731289446352138859541509308039832410414563075288150653644670258666734888379006339140213484531694356 : Int) * (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 : Int) = (-4633092979515773382723959472950054499792707116636057601765289981456744643412232754368699695305762509617213955281534905383391590812863652 : Int) * 1887672051435 * 14744665625324730027004934289554314174757810968269020190251399016303958345462950122565890632198224208399727117273630771484375 := rfl
  have hBridge22 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0) = N3.frac (-4633092979515773382723959472950054499792707116636057601765289981456744643412232754368699695305762509617213955281534905383391590812863652) (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4633092979515773382723959472950054499792707116636057601765289981456744643412232754368699695305762509617213955281534905383391590812863652 : Int) * (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 : Int) = (-9266185959031546765447918945900108999585414233272115203530579962913489286824465508737399390611525019234427910563069810766783181625727304 : Int) * 1 * 27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) = N3.frac (-9266185959031546765447918945900108999585414233272115203530579962913489286824465508737399390611525019234427910563069810766783181625727304) (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3864070976584469381525666971822123349315047583705033239770234734184806516090957650399878834010265614067314778644942840893312465986162456904532445158260498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311351204117 : Int) * (829863370819623896952151376717018328714721370969193460126602894583869248136550519415148491342154107057903617032351480756882450687435513361 : Int) * (3864070976584469381525666971822123349315047583705033239770234734184806516090957650399878834010265614067314778644942840893312465986162456904532445158260498046875 : Int) = (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237 : Int) * 1887672051435 * 2047003330714686166990761092314939547811342193998029049263648867657637030225800351298232831225795551329108338753901862763430381310482326484619140625 := rfl
  have hBridge32 : ((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) = N3.frac (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237) (3864070976584469381525666971822123349315047583705033239770234734184806516090957650399878834010265614067314778644942840893312465986162456904532445158260498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1887672051435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-311351204117 : Int) * (-311351204117 : Int) * (3563305773768821285559225 : Int) = (96939572305105797749689 : Int) * 1887672051435 * 1887672051435 := rfl
  have hBridge37 : (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) = N3.frac (96939572305105797749689) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082E0LogY ^ 2) = (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogY) := pow_two q11EdgeS002G036082E0LogY
  have hBridge39 : (q11EdgeS002G036082E0LogY ^ 2) = N3.frac (96939572305105797749689) (3563305773768821285559225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3563305773768821285559225 - (96939572305105797749689 : Int) * 1) * (3563305773768821285559225 : Int) = (3466366201463715487809536 : Int) * 1 * 3563305773768821285559225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2)) = N3.frac (3466366201463715487809536) (3563305773768821285559225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3864070976584469381525666971822123349315047583705033239770234734184806516090957650399878834010265614067314778644942840893312465986162456904532445158260498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3563305773768821285559225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3758949100548979624051400247974385288669567437784697249266938635904539916806667720574151722452865692164772111222154554003218605244279221299395008921600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3466366201463715487809536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237 : Int) * 3563305773768821285559225 * (3758949100548979624051400247974385288669567437784697249266938635904539916806667720574151722452865692164772111222154554003218605244279221299395008921600000000000 : Int) = (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237 : Int) * 3864070976584469381525666971822123349315047583705033239770234734184806516090957650399878834010265614067314778644942840893312465986162456904532445158260498046875 * (3466366201463715487809536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))) = N3.frac (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237) (3758949100548979624051400247974385288669567437784697249266938635904539916806667720574151722452865692164772111222154554003218605244279221299395008921600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3758949100548979624051400247974385288669567437784697249266938635904539916806667720574151722452865692164772111222154554003218605244279221299395008921600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237 : Int) * (1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000 : Int) = (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237 : Int) * 1 * 3758949100548979624051400247974385288669567437784697249266938635904539916806667720574151722452865692164772111222154554003218605244279221299395008921600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2)))) = N3.frac (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237) (1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G036082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G036082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G036082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197040105915 : Int) * 1099511627776 - (788160423659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G036082E0LogUp - q11EdgeS002G036082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788160423659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (788160423659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (788160423659 : Int) = (1 : Int) * 1099511627776 * (788160423659 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082E0LogUp - q11EdgeS002G036082E0LogDown) / q11EdgeS002G036082E0LogDown) = N3.frac (1) (788160423659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4134844010603877586456540272771823817536524181563166974193632499494993908487334492631566894698152261381249322344370009403540465768707143429334509813760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9266185959031546765447918945900108999585414233272115203530579962913489286824465508737399390611525019234427910563069810766783181625727304 : Int) * 1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000 - (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237 : Int) * 27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125) * (4134844010603877586456540272771823817536524181563166974193632499494993908487334492631566894698152261381249322344370009403540465768707143429334509813760000000000 : Int) = (-1376571164491202211864266713639316171065065533625524325223484862266138828019338709018151800811360341429658175049233398170292893325184158543643953654051654331819 : Int) * 27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 * 1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) = N3.frac (-1376571164491202211864266713639316171065065533625524325223484862266138828019338709018151800811360341429658175049233398170292893325184158543643953654051654331819) (4134844010603877586456540272771823817536524181563166974193632499494993908487334492631566894698152261381249322344370009403540465768707143429334509813760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4134844010603877586456540272771823817536524181563166974193632499494993908487334492631566894698152261381249322344370009403540465768707143429334509813760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1376571164491202211864266713639316171065065533625524325223484862266138828019338709018151800811360341429658175049233398170292893325184158543643953654051654331819 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4134844010603877586456540272771823817536524181563166974193632499494993908487334492631566894698152261381249322344370009403540465768707143429334509813760000000000) * (201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 : Int) = (352616955054910197910852389001491262288251207030328357690582676511896881803658084952449433594690504220279375848750269498048793188252710193284635505811000242908525328737 : Int) * 4134844010603877586456540272771823817536524181563166974193632499494993908487334492631566894698152261381249322344370009403540465768707143429334509813760000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) + ((q11EdgeS002G036082E0LogK : Rat) * L2.lo)) = N3.frac (352616955054910197910852389001491262288251207030328357690582676511896881803658084952449433594690504220279375848750269498048793188252710193284635505811000242908525328737) (201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9266185959031546765447918945900108999585414233272115203530579962913489286824465508737399390611525019234427910563069810766783181625727304 : Int) * 1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000 + (258378959757282381529120257474502935011287415835411431122739438493385308052202462658708269389735630673055219404752263677623305556558921487735391707237 : Int) * 27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125) * (20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000 : Int) = (-6882855816771673944661121174555935190886263097879298477738372826630426493242216767942304825565219780574107000438952163946914665718208070473923495540079654099881 : Int) * 27833093208679860218113947259230366530119576124762325033489292369485234061490835482651039455639470955033991845958113422638651856298828125 * 1879474550274489812025700123987192644334783718892348624633469317952269958403333860287075861226432846082386055611077277001609302622139610649697504460800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) = N3.frac (-6882855816771673944661121174555935190886263097879298477738372826630426493242216767942304825565219780574107000438952163946914665718208070473923495540079654099881) (20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788160423659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6882855816771673944661121174555935190886263097879298477738372826630426493242216767942304825565219780574107000438952163946914665718208070473923495540079654099881 : Int) * 788160423659 + (1 : Int) * 20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000) * (20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000 : Int) = (-6882855816745442964986906839732660951556281674326869148529635195151549174185440408741608127109074755145836809879439394510377080287659962972574962496879654099881 : Int) * 20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000 * 788160423659 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) + ((q11EdgeS002G036082E0LogUp - q11EdgeS002G036082E0LogDown) / q11EdgeS002G036082E0LogDown)) = N3.frac (-6882855816745442964986906839732660951556281674326869148529635195151549174185440408741608127109074755145836809879439394510377080287659962972574962496879654099881) (20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6882855816745442964986906839732660951556281674326869148529635195151549174185440408741608127109074755145836809879439394510377080287659962972574962496879654099881 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000) * (201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 : Int) = (352616955110677464457692715062262532479324391580058141234047881383992511398620561747777322125696724624497418512687768328730493639165077184365669810106988765473505969823 : Int) * 20674220053019387932282701363859119087682620907815834870968162497474969542436672463157834473490761306906246611721850047017702328843535717146672549068800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) + ((q11EdgeS002G036082E0LogUp - q11EdgeS002G036082E0LogDown) / q11EdgeS002G036082E0LogDown)) + ((q11EdgeS002G036082E0LogK : Rat) * L2.hi)) = N3.frac (352616955110677464457692715062262532479324391580058141234047881383992511398620561747777322125696724624497418512687768328730493639165077184365669810106988765473505969823) (201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1920321036679 : Int) * 201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 ≤ (352616955054910197910852389001491262288251207030328357690582676511896881803658084952449433594690504220279375848750269498048793188252710193284635505811000242908525328737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13195332409139083636154291495976054611309585342006411224621095442319292425947878558011099537304915165961607086875230172385065365278484288716030039084084867344380198912 rfl
  have hInt115 : (352616955054910197910852389001491262288251207030328357690582676511896881803658084952449433594690504220279375848750269498048793188252710193284635505811000242908525328737 : Int) * 1099511627776 < ((1920321036679 : Int)+1) * 201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188701347796128376640043964010460655229341009460882601187177366447084707011910250965014627742878300721794707480720961693022183939834169199044444072915915132655619801087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) + ((q11EdgeS002G036082E0LogK : Rat) * L2.lo))) = N3.frac (1920321036679) 1099511627776 := root129_rdn_cert (1920321036679 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1920321036983 : Int)-1) * 201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 < (352616955110677464457692715062262532479324391580058141234047881383992511398620561747777322125696724624497418512687768328730493639165077184365669810106988765473505969823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155259247747576076585296058847636661511627284890200306984878719245659893626529343456946577464995287030332965954162169472278340608743779335470424255519256281740264603647 rfl
  have hInt119 : (352616955110677464457692715062262532479324391580058141234047881383992511398620561747777322125696724624497418512687768328730493639165077184365669810106988765473505969823 : Int) * 1099511627776 ≤ (1920321036983 : Int) * 201896680205267460276198255506436709840650594802889012411798461889403999437858129523025727280183215887756314567596191865407249305112653487760474112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46637432457691383690902196658800048329023309912688705426919742643744105811328786066079149815187928857423348613434022393128908696368874152290049856480743718259735396352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) + ((q11EdgeS002G036082E0LogUp - q11EdgeS002G036082E0LogDown) / q11EdgeS002G036082E0LogDown)) + ((q11EdgeS002G036082E0LogK : Rat) * L2.hi))) = N3.frac (1920321036983) 1099511627776 := root129_rup_cert (1920321036983 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082E0LogPositive.lo = N3.frac (1920321036679) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G036082E0LogPositive.hi = N3.frac (1920321036983) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1920321036679 : Int) * 1099511627776 = (1920321036679 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) + ((q11EdgeS002G036082E0LogK : Rat) * L2.lo))) = q11EdgeS002G036082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1920321036983 : Int) * 1099511627776 = (1920321036983 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082E0LogY * q11EdgeS002G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082E0LogY) * q11EdgeS002G036082E0LogP6) / ((1 : Rat) - (q11EdgeS002G036082E0LogY ^ 2))))) + ((q11EdgeS002G036082E0LogUp - q11EdgeS002G036082E0LogDown) / q11EdgeS002G036082E0LogDown)) + ((q11EdgeS002G036082E0LogK : Rat) * L2.hi))) = q11EdgeS002G036082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082E0LogValue : QI := ⟨((1920321036679 : Rat) / 1099511627776), ((1920321036983 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082E0LogValue_exact : logI q11EdgeS002G036082E0LogArgument = q11EdgeS002G036082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082E0LogArgument q11EdgeS002G036082E0LogK q11EdgeS002G036082E0LogPositive q11EdgeS002G036082E0LogValue q11EdgeS002G036082E0LogK_exact q11EdgeS002G036082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E0LogArgument = N3.frac (145676343992007287760231136591834923348100801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (145676343992007287760231136591834923348100801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145676343992007287760231136591834923348100800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082E0LogPositive.lo = N3.frac (1920321036679) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G036082E0LogPositive.hi = N3.frac (1920321036983) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082E0LogValue.lo = N3.frac (1920321036679) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G036082E0LogValue.hi = N3.frac (1920321036983) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1920321036679 : Int) * 1099511627776 = (1920321036679 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G036082E0LogPositive.lo = q11EdgeS002G036082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1920321036983 : Int) * 1099511627776 = (1920321036983 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082E0LogPositive.hi = q11EdgeS002G036082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082E0AtanMagnitude : Rat := ((255871740435137549167 : Rat) / 21826367850000000000)
def q11EdgeS002G036082E0AtanReduced : Rat := ((21826367850000000000 : Rat) / 255871740435137549167)
def q11EdgeS002G036082E0AtanRatio : Rat := ((21826367850000000000 : Rat) / 255871740435137549167)
def q11EdgeS002G036082E0AtanDown : Rat := ((46895263233 : Rat) / 549755813888)
def q11EdgeS002G036082E0AtanUp : Rat := ((93790526467 : Rat) / 1099511627776)
def q11EdgeS002G036082E0AtanIndex : Nat := 0
theorem q11EdgeS002G036082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082E0AtanArgument = q11EdgeS002G036082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082E0AtanArgument = N3.frac (255871740435137549167) (21826367850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21826367850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21826367849999999999 rfl
  have hInt5 : (0 : Int) * 21826367850000000000 ≤ (255871740435137549167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255871740435137549167 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082E0AtanMagnitude = N3.frac (255871740435137549167) (21826367850000000000) := rfl
  have hInt8 : (21826367850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21826367850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255871740435137549167 : Int) * 21826367850000000000 = (255871740435137549167 : Int) * 21826367850000000000 := rfl
  have hBridge11 : q11EdgeS002G036082E0AtanArgument = q11EdgeS002G036082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082E0AtanMagnitude = q11EdgeS002G036082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G036082E0AtanMagnitude = N3.frac (255871740435137549167) (21826367850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21826367850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21826367849999999999 rfl
  have hInt5 : (1 : Int) * 21826367850000000000 < (255871740435137549167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234045372585137549166 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21826367850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21826367850000000000 * (255871740435137549167 : Int) = (21826367850000000000 : Int) * 1 * (255871740435137549167 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082E0AtanMagnitude) = N3.frac (21826367850000000000) (255871740435137549167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082E0AtanReduced = N3.frac (21826367850000000000) (255871740435137549167) := rfl
  have hInt14 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21826367850000000000 : Int) * 255871740435137549167 = (21826367850000000000 : Int) * 255871740435137549167 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082E0AtanMagnitude) = q11EdgeS002G036082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082E0AtanIndex_exact : atIdx q11EdgeS002G036082E0AtanReduced = q11EdgeS002G036082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G036082E0AtanReduced = N3.frac (21826367850000000000) (255871740435137549167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (255871740435137549167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255871740435137549166 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21826367850000000000 : Int) * 8 < (1 : Int) * 255871740435137549167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81260797635137549166 rfl
  have hBridge13 : q11EdgeS002G036082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082E0AtanIndex]
theorem q11EdgeS002G036082E0AtanRatio_exact : (q11EdgeS002G036082E0AtanReduced - (q11EdgeS002G036082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082E0AtanReduced * ((q11EdgeS002G036082E0AtanIndex : Rat) / 4)) = q11EdgeS002G036082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G036082E0AtanReduced = N3.frac (21826367850000000000) (255871740435137549167) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21826367850000000000 : Int) * 1 - (0 : Int) * 255871740435137549167) * (255871740435137549167 : Int) = (21826367850000000000 : Int) * 255871740435137549167 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082E0AtanReduced - ((q11EdgeS002G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (21826367850000000000) (255871740435137549167) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21826367850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 255871740435137549167 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082E0AtanReduced * ((q11EdgeS002G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082E0AtanReduced * ((q11EdgeS002G036082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21826367850000000000 : Int) * 1 * (255871740435137549167 : Int) = (21826367850000000000 : Int) * 255871740435137549167 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082E0AtanReduced - ((q11EdgeS002G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082E0AtanReduced * ((q11EdgeS002G036082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21826367850000000000) (255871740435137549167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082E0AtanRatio = N3.frac (21826367850000000000) (255871740435137549167) := rfl
  have hInt35 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (255871740435137549167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21826367850000000000 : Int) * 255871740435137549167 = (21826367850000000000 : Int) * 255871740435137549167 := rfl
  have hBridge38 : ((q11EdgeS002G036082E0AtanReduced - ((q11EdgeS002G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082E0AtanReduced * ((q11EdgeS002G036082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082E0AtanDown_exact : rdn q11EdgeS002G036082E0AtanRatio = q11EdgeS002G036082E0AtanDown := by
  have hBridge1 : q11EdgeS002G036082E0AtanRatio = N3.frac (21826367850000000000) (255871740435137549167) := rfl
  have hInt2 : 0 < (255871740435137549167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93790526466 : Int) * 255871740435137549167 ≤ (21826367850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8002740102110246178 rfl
  have hInt4 : (21826367850000000000 : Int) * 1099511627776 < ((93790526466 : Int)+1) * 255871740435137549167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247869000333027302988 rfl
  have hBridge5 : (rdn q11EdgeS002G036082E0AtanRatio) = N3.frac (93790526466) 1099511627776 := root129_rdn_cert (93790526466 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93790526466 : Int) * 549755813888 = (46895263233 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082E0AtanRatio) = q11EdgeS002G036082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082E0AtanUp_exact : rup q11EdgeS002G036082E0AtanRatio = q11EdgeS002G036082E0AtanUp := by
  have hBridge1 : q11EdgeS002G036082E0AtanRatio = N3.frac (21826367850000000000) (255871740435137549167) := rfl
  have hInt2 : 0 < (255871740435137549167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93790526467 : Int)-1) * 255871740435137549167 < (21826367850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8002740102110246177 rfl
  have hInt4 : (21826367850000000000 : Int) * 1099511627776 ≤ (93790526467 : Int) * 255871740435137549167 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247869000333027302989 rfl
  have hBridge5 : (rup q11EdgeS002G036082E0AtanRatio) = N3.frac (93790526467) 1099511627776 := root129_rup_cert (93790526467 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082E0AtanUp = N3.frac (93790526467) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93790526467 : Int) * 1099511627776 = (93790526467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082E0AtanRatio) = q11EdgeS002G036082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082E0AtanH0 : Rat := ((138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859 : Rat) / (55 * 2 ^ 390))
def q11EdgeS002G036082E0AtanH1 : Rat := ((456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247 : Rat) / (165 * 2 ^ 312))
def q11EdgeS002G036082E0AtanH2 : Rat := ((302107373670970172326151720830878536784550906166113041855133021331528699 : Rat) / (55 * 2 ^ 234))
def q11EdgeS002G036082E0AtanH3 : Rat := ((999129719629604367972402332979737147938431961095 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G036082E0AtanH4 : Rat := ((3304753512516998975931383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G036082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082E0AtanP1 : Rat := ((2199165713692361612289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G036082E0AtanP2 : Rat := ((4836329836280034206966101096285423555819521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G036082E0AtanP3 : Rat := ((10635890756054443817435235173877736415833178481319935948259693569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G036082E0AtanP4 : Rat := ((23390086285292462476579926702186138573575709284956241721355031438806691220105924669441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G036082E0AtanP5 : Rat := ((51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G036082E0AtanP6 : Rat := ((113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G036082E0AtanH6_exact : hsum (-q11EdgeS002G036082E0AtanDown ^ 2) 6 0 = q11EdgeS002G036082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge8 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (-2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082E0AtanH5_exact : hsum (-q11EdgeS002G036082E0AtanDown ^ 2) 5 1 = q11EdgeS002G036082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge8 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (-2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2199165713692361612289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH6)) = q11EdgeS002G036082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E0AtanDown ^ 2) 5 0 q11EdgeS002G036082E0AtanH6 q11EdgeS002G036082E0AtanH5 q11EdgeS002G036082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0a65fd0c0fa77201 : q11EdgeS002G036082E0AtanH4 = N3.frac (3304753512516998975931383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanH4_exact : hsum (-q11EdgeS002G036082E0AtanDown ^ 2) 4 2 = q11EdgeS002G036082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge8 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (-2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E0AtanH4 = N3.frac (3304753512516998975931383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0a65fd0c0fa77201
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2199165713692361612289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2199165713692361612289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH5) = N3.frac (-2199165713692361612289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2199165713692361612289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304753512516998975931383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH5)) = N3.frac (3304753512516998975931383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304753512516998975931383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304753512516998975931383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH5)) = q11EdgeS002G036082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E0AtanDown ^ 2) 4 1 q11EdgeS002G036082E0AtanH5 q11EdgeS002G036082E0AtanH4 q11EdgeS002G036082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6309874965d9f358 : q11EdgeS002G036082E0AtanH3 = N3.frac (999129719629604367972402332979737147938431961095) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanH3_exact : hsum (-q11EdgeS002G036082E0AtanDown ^ 2) 3 3 = q11EdgeS002G036082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge8 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (-2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E0AtanH3 = N3.frac (999129719629604367972402332979737147938431961095) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6309874965d9f358
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E0AtanH4 = N3.frac (3304753512516998975931383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0a65fd0c0fa77201
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2199165713692361612289 : Int) * (3304753512516998975931383 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-807522290770198327518712787529632582145951743 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH4) = N3.frac (-807522290770198327518712787529632582145951743) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-807522290770198327518712787529632582145951743 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999129719629604367972402332979737147938431961095 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH4)) = N3.frac (999129719629604367972402332979737147938431961095) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999129719629604367972402332979737147938431961095 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999129719629604367972402332979737147938431961095 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH4)) = q11EdgeS002G036082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E0AtanDown ^ 2) 3 2 q11EdgeS002G036082E0AtanH4 q11EdgeS002G036082E0AtanH3 q11EdgeS002G036082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b3447fc0f8bc9391 : q11EdgeS002G036082E0AtanH2 = N3.frac (302107373670970172326151720830878536784550906166113041855133021331528699) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanH2_exact : hsum (-q11EdgeS002G036082E0AtanDown ^ 2) 2 4 = q11EdgeS002G036082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge8 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (-2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E0AtanH2 = N3.frac (302107373670970172326151720830878536784550906166113041855133021331528699) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b3447fc0f8bc9391
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E0AtanH3 = N3.frac (999129719629604367972402332979737147938431961095) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6309874965d9f358
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2199165713692361612289 : Int) * (999129719629604367972402332979737147938431961095 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-313893117562926864195507421862116624659577721876793314403608903128065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH3) = N3.frac (-313893117562926864195507421862116624659577721876793314403608903128065) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-313893117562926864195507421862116624659577721876793314403608903128065 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (302107373670970172326151720830878536784550906166113041855133021331528699 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH3)) = N3.frac (302107373670970172326151720830878536784550906166113041855133021331528699) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (302107373670970172326151720830878536784550906166113041855133021331528699 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (302107373670970172326151720830878536784550906166113041855133021331528699 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH3)) = q11EdgeS002G036082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E0AtanDown ^ 2) 2 3 q11EdgeS002G036082E0AtanH3 q11EdgeS002G036082E0AtanH2 q11EdgeS002G036082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59adb05de73f0b6a : q11EdgeS002G036082E0AtanH1 = N3.frac (456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanH1_exact : hsum (-q11EdgeS002G036082E0AtanDown ^ 2) 1 5 = q11EdgeS002G036082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge8 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (-2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E0AtanH1 = N3.frac (456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59adb05de73f0b6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E0AtanH2 = N3.frac (302107373670970172326151720830878536784550906166113041855133021331528699) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b3447fc0f8bc9391
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2199165713692361612289 : Int) * (302107373670970172326151720830878536784550906166113041855133021331528699 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-664384178030844094744602614793778524757492511368072943349908430881445558935958426628714582011 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH2) = N3.frac (-664384178030844094744602614793778524757492511368072943349908430881445558935958426628714582011) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-664384178030844094744602614793778524757492511368072943349908430881445558935958426628714582011 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH2)) = N3.frac (456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH2)) = q11EdgeS002G036082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E0AtanDown ^ 2) 1 4 q11EdgeS002G036082E0AtanH2 q11EdgeS002G036082E0AtanH1 q11EdgeS002G036082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f344dac14eea0eb2 : q11EdgeS002G036082E0AtanH0 = N3.frac (138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanH0_exact : hsum (-q11EdgeS002G036082E0AtanDown ^ 2) 0 6 = q11EdgeS002G036082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge8 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (-2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082E0AtanH0 = N3.frac (138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f344dac14eea0eb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082E0AtanH1 = N3.frac (456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59adb05de73f0b6a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-2199165713692361612289 : Int) * (456910312214540493230321636840483376547402322190957899713259995137910682533876617889109617119247 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-334940497618229904399520527221283823451478038890465271234256055714877913503619186700054517696769383033816109497875461 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH1) = N3.frac (-334940497618229904399520527221283823451478038890465271234256055714877913503619186700054517696769383033816109497875461) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-334940497618229904399520527221283823451478038890465271234256055714877913503619186700054517696769383033816109497875461 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH1)) = N3.frac (138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082E0AtanDown ^ 2)) * q11EdgeS002G036082E0AtanH1)) = q11EdgeS002G036082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082E0AtanDown ^ 2) 0 5 q11EdgeS002G036082E0AtanH1 q11EdgeS002G036082E0AtanH0 q11EdgeS002G036082E0AtanH1_exact hBridge33
theorem q11EdgeS002G036082E0AtanP0_exact : (q11EdgeS002G036082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ec35f55b47b612f : q11EdgeS002G036082E0AtanP1 = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanP1_exact : (q11EdgeS002G036082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G036082E0AtanP1 = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4ec35f55b47b612f
  have hBridge2 : q11EdgeS002G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge10 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2199165713692361612289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E0AtanP0 * (q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2199165713692361612289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2199165713692361612289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E0AtanP0 * (q11EdgeS002G036082E0AtanDown ^ 2)) = q11EdgeS002G036082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0AtanDown ^ 2) 0 q11EdgeS002G036082E0AtanP0 q11EdgeS002G036082E0AtanP1 q11EdgeS002G036082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2c041102b3b9c45d : q11EdgeS002G036082E0AtanP2 = N3.frac (4836329836280034206966101096285423555819521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanP2_exact : (q11EdgeS002G036082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G036082E0AtanP2 = N3.frac (4836329836280034206966101096285423555819521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2c041102b3b9c45d
  have hBridge2 : q11EdgeS002G036082E0AtanP1 = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4ec35f55b47b612f
  have hBridge3 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge10 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2199165713692361612289 : Int) * (2199165713692361612289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4836329836280034206966101096285423555819521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E0AtanP1 * (q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (4836329836280034206966101096285423555819521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4836329836280034206966101096285423555819521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4836329836280034206966101096285423555819521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E0AtanP1 * (q11EdgeS002G036082E0AtanDown ^ 2)) = q11EdgeS002G036082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0AtanDown ^ 2) 1 q11EdgeS002G036082E0AtanP1 q11EdgeS002G036082E0AtanP2 q11EdgeS002G036082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4818ddfcdd4a41f4 : q11EdgeS002G036082E0AtanP3 = N3.frac (10635890756054443817435235173877736415833178481319935948259693569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanP3_exact : (q11EdgeS002G036082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G036082E0AtanP3 = N3.frac (10635890756054443817435235173877736415833178481319935948259693569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4818ddfcdd4a41f4
  have hBridge2 : q11EdgeS002G036082E0AtanP2 = N3.frac (4836329836280034206966101096285423555819521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2c041102b3b9c45d
  have hBridge3 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge10 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4836329836280034206966101096285423555819521 : Int) * (2199165713692361612289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10635890756054443817435235173877736415833178481319935948259693569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E0AtanP2 * (q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (10635890756054443817435235173877736415833178481319935948259693569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10635890756054443817435235173877736415833178481319935948259693569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10635890756054443817435235173877736415833178481319935948259693569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E0AtanP2 * (q11EdgeS002G036082E0AtanDown ^ 2)) = q11EdgeS002G036082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0AtanDown ^ 2) 2 q11EdgeS002G036082E0AtanP2 q11EdgeS002G036082E0AtanP3 q11EdgeS002G036082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2cf21d28997c549f : q11EdgeS002G036082E0AtanP4 = N3.frac (23390086285292462476579926702186138573575709284956241721355031438806691220105924669441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanP4_exact : (q11EdgeS002G036082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G036082E0AtanP4 = N3.frac (23390086285292462476579926702186138573575709284956241721355031438806691220105924669441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2cf21d28997c549f
  have hBridge2 : q11EdgeS002G036082E0AtanP3 = N3.frac (10635890756054443817435235173877736415833178481319935948259693569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4818ddfcdd4a41f4
  have hBridge3 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge10 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10635890756054443817435235173877736415833178481319935948259693569 : Int) * (2199165713692361612289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (23390086285292462476579926702186138573575709284956241721355031438806691220105924669441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E0AtanP3 * (q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (23390086285292462476579926702186138573575709284956241721355031438806691220105924669441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23390086285292462476579926702186138573575709284956241721355031438806691220105924669441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (23390086285292462476579926702186138573575709284956241721355031438806691220105924669441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E0AtanP3 * (q11EdgeS002G036082E0AtanDown ^ 2)) = q11EdgeS002G036082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0AtanDown ^ 2) 3 q11EdgeS002G036082E0AtanP3 q11EdgeS002G036082E0AtanP4 q11EdgeS002G036082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea42a271b890d645 : q11EdgeS002G036082E0AtanP5 = N3.frac (51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanP5_exact : (q11EdgeS002G036082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G036082E0AtanP5 = N3.frac (51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ea42a271b890d645
  have hBridge2 : q11EdgeS002G036082E0AtanP4 = N3.frac (23390086285292462476579926702186138573575709284956241721355031438806691220105924669441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2cf21d28997c549f
  have hBridge3 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge10 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23390086285292462476579926702186138573575709284956241721355031438806691220105924669441 : Int) * (2199165713692361612289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E0AtanP4 * (q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E0AtanP4 * (q11EdgeS002G036082E0AtanDown ^ 2)) = q11EdgeS002G036082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0AtanDown ^ 2) 4 q11EdgeS002G036082E0AtanP4 q11EdgeS002G036082E0AtanP5 q11EdgeS002G036082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_873a951d1e12330a : q11EdgeS002G036082E0AtanP6 = N3.frac (113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanP6_exact : (q11EdgeS002G036082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G036082E0AtanP6 = N3.frac (113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_873a951d1e12330a
  have hBridge2 : q11EdgeS002G036082E0AtanP5 = N3.frac (51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ea42a271b890d645
  have hBridge3 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46895263233 : Int) * (46895263233 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2199165713692361612289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082E0AtanDown ^ 2) = (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanDown) := pow_two q11EdgeS002G036082E0AtanDown
  have hBridge10 : (q11EdgeS002G036082E0AtanDown ^ 2) = N3.frac (2199165713692361612289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51438675798921117507897556455684830048973465312919566231283135891272111214989569936549424653928350128360449 : Int) * (2199165713692361612289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082E0AtanP5 * (q11EdgeS002G036082E0AtanDown ^ 2)) = N3.frac (113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082E0AtanP5 * (q11EdgeS002G036082E0AtanDown ^ 2)) = q11EdgeS002G036082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082E0AtanDown ^ 2) 5 q11EdgeS002G036082E0AtanP5 q11EdgeS002G036082E0AtanP6 q11EdgeS002G036082E0AtanP5_exact hBridge19
def q11EdgeS002G036082E0AtanSeries : QI := ⟨((1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Rat) / (55 * 2 ^ 507)), ((1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Rat) / (55 * 2 ^ 507))⟩
def q11EdgeS002G036082E0AtanShifted : QI := ⟨((1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Rat) / (55 * 2 ^ 507)), ((1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Rat) / (55 * 2 ^ 507))⟩
def q11EdgeS002G036082E0AtanPositive : QI := ⟨((653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409 : Rat) / (1049041748046875 * 2 ^ 507)), ((653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063 : Rat) / (1049041748046875 * 2 ^ 507))⟩
def q11EdgeS002G036082E0AtanValue : QI := ⟨((1633544798371 : Rat) / 1099511627776), ((1633544798373 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1d031ee2a73e531d : q11EdgeS002G036082E0AtanSeries.lo = N3.frac (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413) (((55 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d29281acfdd28ad : q11EdgeS002G036082E0AtanSeries.hi = N3.frac (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563) (((55 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanSeries_exact : atser q11EdgeS002G036082E0AtanRatio = q11EdgeS002G036082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082E0AtanRatio q11EdgeS002G036082E0AtanDown q11EdgeS002G036082E0AtanUp q11EdgeS002G036082E0AtanH0 q11EdgeS002G036082E0AtanP6 q11EdgeS002G036082E0AtanSeries
    q11EdgeS002G036082E0AtanDown_exact q11EdgeS002G036082E0AtanUp_exact q11EdgeS002G036082E0AtanH0_exact q11EdgeS002G036082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E0AtanDown = N3.frac (46895263233) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G036082E0AtanUp = N3.frac (93790526467) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082E0AtanH0 = N3.frac (138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f344dac14eea0eb2
  have hBridge7 : q11EdgeS002G036082E0AtanP6 = N3.frac (113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_873a951d1e12330a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (46895263233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46895263233 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (46895263233 : Int) * (138360121313690336922822700625284236770429204193147906999943736727230062722166562165478162699498133672605514416382116859 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (6488434309955322116644229751210657978794775321028378473665364850013103710307101476820756945106166855569056639523615737616572145147 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanH0) = N3.frac (6488434309955322116644229751210657978794775321028378473665364850013103710307101476820756945106166855569056639523615737616572145147) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46895263233 : Int) * (113122172174724368525164502958321460056235905075313749256102907224871034372064875781106177574384201443678606698442477573779957761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5304894041622447331207289350858092097170077751652838961429103766046904681354973211508420685273188564577806884974137036931110298021716301313 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanP6) = N3.frac (5304894041622447331207289350858092097170077751652838961429103766046904681354973211508420685273188564577806884974137036931110298021716301313) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5304894041622447331207289350858092097170077751652838961429103766046904681354973211508420685273188564577806884974137036931110298021716301313 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (408068772432495948554406873142930161320775211665602997033007982003608052411921016269878514251783735736754375767241310533162330617055100101 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanP6) / (13 : Rat)) = N3.frac (408068772432495948554406873142930161320775211665602997033007982003608052411921016269878514251783735736754375767241310533162330617055100101) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((6488434309955322116644229751210657978794775321028378473665364850013103710307101476820756945106166855569056639523615737616572145147 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (408068772432495948554406873142930161320775211665602997033007982003608052411921016269878514251783735736754375767241310533162330617055100101 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((55 * 2 ^ 507 : Nat) : Int) : Int) = (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanH0) - ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanP6) / (13 : Rat))) = N3.frac (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413) (((55 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((6488434309955322116644229751210657978794775321028378473665364850013103710307101476820756945106166855569056639523615737616572145147 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (408068772432495948554406873142930161320775211665602997033007982003608052411921016269878514251783735736754375767241310533162330617055100101 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((55 * 2 ^ 507 : Nat) : Int) : Int) = (1961008941544627110866487582359794260737909408706197704744268478706527743165573174779604080362084965203338358656804019777505554352411119878991230467837523 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanH0) + ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanP6) / (13 : Rat))) = N3.frac (1961008941544627110866487582359794260737909408706197704744268478706527743165573174779604080362084965203338358656804019777505554352411119878991230467837523) (((55 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((93790526467 : Int) * 549755813888 - (46895263233 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G036082E0AtanUp - q11EdgeS002G036082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((1961008941544627110866487582359794260737909408706197704744268478706527743165573174779604080362084965203338358656804019777505554352411119878991230467837523 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 507 : Nat) : Int)) * (((55 * 2 ^ 507 : Nat) : Int) : Int) = (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Int) * ((55 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanH0) + ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G036082E0AtanUp - q11EdgeS002G036082E0AtanDown)) = N3.frac (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563) (((55 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082E0AtanSeries.lo = N3.frac (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d031ee2a73e531d
  have hBridge52 : q11EdgeS002G036082E0AtanSeries.hi = N3.frac (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d29281acfdd28ad
  have hInt53 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Int) * ((55 * 2 ^ 507 : Nat) : Int) = (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Int) * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanH0) - ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanP6) / (13 : Rat))) = q11EdgeS002G036082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Int) * ((55 * 2 ^ 507 : Nat) : Int) = (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Int) * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanH0) + ((q11EdgeS002G036082E0AtanDown * q11EdgeS002G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G036082E0AtanUp - q11EdgeS002G036082E0AtanDown)) = q11EdgeS002G036082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_996885f725ad95fe : q11EdgeS002G036082E0AtanShifted.lo = N3.frac (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413) (((55 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e8fd0cab49d4b29 : q11EdgeS002G036082E0AtanShifted.hi = N3.frac (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563) (((55 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanShifted_exact : atanS q11EdgeS002G036082E0AtanReduced = q11EdgeS002G036082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082E0AtanReduced q11EdgeS002G036082E0AtanRatio q11EdgeS002G036082E0AtanIndex q11EdgeS002G036082E0AtanSeries q11EdgeS002G036082E0AtanShifted
    q11EdgeS002G036082E0AtanIndex_exact q11EdgeS002G036082E0AtanRatio_exact q11EdgeS002G036082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E0AtanSeries.lo = N3.frac (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d031ee2a73e531d
  have hBridge5 : q11EdgeS002G036082E0AtanSeries.hi = N3.frac (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d29281acfdd28ad
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 507 : Nat) : Int) + (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Int) * 1) * (((55 * 2 ^ 507 : Nat) : Int) : Int) = (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Int) * 1 * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082E0AtanSeries.lo) = N3.frac (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413) (((55 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 507 : Nat) : Int) + (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Int) * 1) * (((55 * 2 ^ 507 : Nat) : Int) : Int) = (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Int) * 1 * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082E0AtanSeries.hi) = N3.frac (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563) (((55 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082E0AtanShifted.lo = N3.frac (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_996885f725ad95fe
  have hBridge17 : q11EdgeS002G036082E0AtanShifted.hi = N3.frac (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e8fd0cab49d4b29
  have hInt18 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Int) * ((55 * 2 ^ 507 : Nat) : Int) = (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Int) * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082E0AtanSeries.lo) = q11EdgeS002G036082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Int) * ((55 * 2 ^ 507 : Nat) : Int) = (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Int) * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082E0AtanSeries.hi) = q11EdgeS002G036082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4775e0488d801c5d : q11EdgeS002G036082E0AtanPositive.lo = N3.frac (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_feedc52dd172f08c : q11EdgeS002G036082E0AtanPositive.hi = N3.frac (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082E0AtanPositive_exact : atanP q11EdgeS002G036082E0AtanMagnitude = q11EdgeS002G036082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082E0AtanMagnitude q11EdgeS002G036082E0AtanReduced q11EdgeS002G036082E0AtanShifted q11EdgeS002G036082E0AtanPositive
    q11EdgeS002G036082E0AtanReduced_exact q11EdgeS002G036082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E0AtanMagnitude = N3.frac (255871740435137549167) (21826367850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21826367850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21826367849999999999 rfl
  have hInt7 : (1 : Int) * 21826367850000000000 < (255871740435137549167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234045372585137549166 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082E0AtanShifted.lo = N3.frac (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_996885f725ad95fe
  have hBridge24 : q11EdgeS002G036082E0AtanShifted.hi = N3.frac (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563) (((55 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e8fd0cab49d4b29
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 507 : Nat) : Int) - (1961008941565586116026079815358572074170358645378093810438430272321915149510714220389355924735451278151152330631143678128540388856714054286017702109908563 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) = (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409 : Int) * 100000000000000000000 * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082E0AtanShifted.hi) = N3.frac (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 507 : Nat) : Int) - (1961008941544582223301520007805453275981863686388452419470985262376854112287552777893838769050295278566770662445872976796171157808252472022623354406826413 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) = (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063 : Int) * 200000000000000000000 * ((55 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082E0AtanShifted.lo) = N3.frac (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082E0AtanPositive.lo = N3.frac (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4775e0488d801c5d
  have hBridge46 : q11EdgeS002G036082E0AtanPositive.hi = N3.frac (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_feedc52dd172f08c
  have hInt47 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) = (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082E0AtanShifted.hi) = q11EdgeS002G036082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) = (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082E0AtanShifted.lo) = q11EdgeS002G036082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082E0AtanValue_exact : atanI q11EdgeS002G036082E0AtanArgument = q11EdgeS002G036082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082E0AtanArgument q11EdgeS002G036082E0AtanMagnitude q11EdgeS002G036082E0AtanPositive q11EdgeS002G036082E0AtanValue
    q11EdgeS002G036082E0AtanMagnitude_exact q11EdgeS002G036082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E0AtanArgument = N3.frac (255871740435137549167) (21826367850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21826367850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21826367849999999999 rfl
  have hInt7 : (0 : Int) * 21826367850000000000 ≤ (255871740435137549167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255871740435137549167 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082E0AtanPositive.lo = N3.frac (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4775e0488d801c5d
  have hBridge10 : q11EdgeS002G036082E0AtanPositive.hi = N3.frac (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063) (((1049041748046875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_feedc52dd172f08c
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1633544798371 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) ≤ (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 224635481529642227606201635435302785176101146479930525528829328542878407997031066051973531761593235721861394316599202931830472862778884503692556950175513726741469200384 rfl
  have hInt13 : (653027989530440414143191803940085747503952526406187007735146113457622724863947661516055271551519289426539321603422090124188909130418012934833669373802492828896879940409 : Int) * 1099511627776 < ((1633544798371 : Int)+1) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 214906714354849478572327254519575030673301472007297412512139971372373932828791933260965567549746433817442237585294849571848602112864906067433099830624486273258530799615 rfl
  have hBridge14 : (rdn q11EdgeS002G036082E0AtanPositive.lo) = N3.frac (1633544798371) 1099511627776 := root129_rdn_cert (1633544798371 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1633544798373 : Int)-1) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) < (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 225576844412519793090029303740039852953793163973136188101349976080751859328107208089372111201246401676157984172521428355385701584621864450608529159401571685213969317887 rfl
  have hInt17 : (653027989530841031606108810565281498541797360472920804448507296814208740904997109503659433106210614498184539030392429473250502039844734445967221832250851666701238693063 : Int) * 1099511627776 ≤ (1633544798373 : Int) * ((1049041748046875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 213965351471971913088499586214837962895609454514091749939619323834500481497715791223566988110093267863145647729372624148293373391021926120517127621398428314786030682112 rfl
  have hBridge18 : (rup q11EdgeS002G036082E0AtanPositive.hi) = N3.frac (1633544798373) 1099511627776 := root129_rup_cert (1633544798373 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082E0AtanValue.lo = N3.frac (1633544798371) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G036082E0AtanValue.hi = N3.frac (1633544798373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633544798371 : Int) * 1099511627776 = (1633544798371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082E0AtanPositive.lo) = q11EdgeS002G036082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633544798373 : Int) * 1099511627776 = (1633544798373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082E0AtanPositive.hi) = q11EdgeS002G036082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082E0 : EV := ⟨⟨((-15491257 : Rat) / 1099511627776), ((-15490893 : Rat) / 1099511627776)⟩, ⟨((1920321036679 : Rat) / 2199023255552), ((1920321036983 : Rat) / 2199023255552)⟩, ⟨((1633544798371 : Rat) / 1099511627776), ((1633544798373 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G036082E0AtU_exact : edge q11EdgeS002G036082E0U q11EdgeS002G036082Y = q11EdgeS002G036082E0 := by
  refine q11Edge082_exact q11EdgeS002G036082E0U q11EdgeS002G036082Y q11EdgeS002G036082E0LogArgument q11EdgeS002G036082E0AtanArgument q11EdgeS002G036082E0LogValue q11EdgeS002G036082E0AtanValue q11EdgeS002G036082E0
    q11EdgeS002G036082E0LogArgument_exact q11EdgeS002G036082E0AtanArgument_exact q11EdgeS002G036082E0LogValue_exact q11EdgeS002G036082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082E0U = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (12025971800451464810849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025971800451464810849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082E0LogValue.lo = N3.frac (1920321036679) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G036082E0LogValue.hi = N3.frac (1920321036983) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1920321036679 : Int) * (2199023255552 : Int) = (1920321036679 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.lo) = N3.frac (1920321036679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1920321036983 : Int) * (2199023255552 : Int) = (1920321036983 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.hi) = N3.frac (1920321036983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082E0AtanValue.lo = N3.frac (1633544798371) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G036082E0AtanValue.hi = N3.frac (1633544798373) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1920321036679 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-278702218873 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.lo) - (1 : Rat)) = N3.frac (-278702218873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12025971800451464810849 : Int) * (-278702218873 : Int) * (11083372942183015634351958261760000 : Int) = (-3351665024889950025926695542953177 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3351665024889950025926695542953177) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (1633544798371 : Int) * (8658885111080480964337467392 : Int) = (2618366303795121497344453125 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082E0AtanValue.lo) = N3.frac (2618366303795121497344453125) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3351665024889950025926695542953177 : Int) * 8658885111080480964337467392 + (2618366303795121497344453125 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (-156156032194509325795542953177 : Int) * 11083372942183015634351958261760000 * 8658885111080480964337467392 := rfl
  have hBridge57 : ((q11EdgeS002G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E0AtanValue.lo)) = N3.frac (-156156032194509325795542953177) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1920321036983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-278702218569 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.hi) - (1 : Rat)) = N3.frac (-278702218569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12025971800451464810849 : Int) * (-278702218569 : Int) * (11083372942183015634351958261760000 : Int) = (-3351665021234054598589450240455081 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3351665021234054598589450240455081) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (1633544798373 : Int) * (8658885111080480964337467392 : Int) = (2618366303798327245122421875 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082E0AtanValue.hi) = N3.frac (2618366303798327245122421875) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3351665021234054598589450240455081 : Int) * 8658885111080480964337467392 + (2618366303798327245122421875 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (-156152372195724832750240455081 : Int) * 11083372942183015634351958261760000 * 8658885111080480964337467392 := rfl
  have hBridge77 : ((q11EdgeS002G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E0AtanValue.hi)) = N3.frac (-156152372195724832750240455081) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-15491257 : Int) * 11083372942183015634351958261760000 ≤ (-156156032194509325795542953177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5528976825971694475272828011675648 rfl
  have hInt80 : (-156156032194509325795542953177 : Int) * 1099511627776 < ((-15491257 : Int)+1) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5554396116211321159079130250084351 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E0AtanValue.lo))) = N3.frac (-15491257) 1099511627776 := root129_rdn_cert (-15491257 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-15490893 : Int)-1) * 11083372942183015634351958261760000 < (-156152372195724832750240455081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6475820009666686706503831093510143 rfl
  have hInt84 : (-156152372195724832750240455081 : Int) * 1099511627776 ≤ (-15490893 : Int) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4607552932516328927848127168249856 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E0AtanValue.hi))) = N3.frac (-15490893) 1099511627776 := root129_rup_cert (-15490893 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082E0.g.lo = N3.frac (-15491257) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-15491257 : Int) * 1099511627776 = (-15491257 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E0AtanValue.lo))) = q11EdgeS002G036082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082E0.g.hi = N3.frac (-15490893) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-15490893 : Int) * 1099511627776 = (-15490893 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082E0AtanValue.hi))) = q11EdgeS002G036082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082E0.l.lo = N3.frac (1920321036679) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1920321036679 : Int) * 2199023255552 = (1920321036679 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.lo) = q11EdgeS002G036082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082E0.l.hi = N3.frac (1920321036983) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1920321036983 : Int) * 2199023255552 = (1920321036983 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082E0LogValue.hi) = q11EdgeS002G036082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082E0.a.lo = N3.frac (1633544798371) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1633544798371 : Int) * 1099511627776 = (1633544798371 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G036082E0AtanValue.lo = q11EdgeS002G036082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082E0.a.hi = N3.frac (1633544798373) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1633544798373 : Int) * 1099511627776 = (1633544798373 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G036082E0AtanValue.hi = q11EdgeS002G036082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082E0_exact : edge (q11EdgeS002G036082X) q11EdgeS002G036082Y = q11EdgeS002G036082E0 := by
  rw [q11EdgeS002G036082E0U_exact]
  exact q11EdgeS002G036082E0AtU_exact

end Li2Lean.P0.Q11Data
end
