/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082P03U : Rat := ((555242398164243798759 : Rat) / 314364166454793861250)
def q11EdgeS002G020082P03LogArgument : Rat := ((311349081752175797817730756094786889940081 : Rat) / 98824829150817341994389391230684251562500)
def q11EdgeS002G020082P03AtanArgument : Rat := ((187013269843126911 : Rat) / 18616268750000000)
theorem q11EdgeS002G020082P03U_exact : q11EdgeS002G020082X - pinnedEdge 3 = q11EdgeS002G020082P03U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314364166454793861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (20 : Int) * 1257456665819175445000) * (314364166454793861250 : Int) = (555242398164243798759 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 3) = N3.frac (555242398164243798759) (314364166454793861250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P03U = N3.frac (555242398164243798759) (314364166454793861250) := rfl
  have hInt9 : (314364166454793861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314364166454793861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (555242398164243798759 : Int) * 314364166454793861250 = (555242398164243798759 : Int) * 314364166454793861250 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 3) = q11EdgeS002G020082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P03LogArgument_exact : q11EdgeS002G020082P03U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P03LogArgument := by
  have hBridge1 : q11EdgeS002G020082P03U = N3.frac (555242398164243798759) (314364166454793861250) := rfl
  have hInt2 : (314364166454793861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314364166454793861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98824829150817341994389391230684251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555242398164243798759 : Int) * (555242398164243798759 : Int) * (98824829150817341994389391230684251562500 : Int) = (308294120719180645386129193594786889940081 : Int) * 314364166454793861250 * 314364166454793861250 := rfl
  have hBridge6 : (q11EdgeS002G020082P03U * q11EdgeS002G020082P03U) = N3.frac (308294120719180645386129193594786889940081) (98824829150817341994389391230684251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03U ^ 2) = (q11EdgeS002G020082P03U * q11EdgeS002G020082P03U) := pow_two q11EdgeS002G020082P03U
  have hBridge8 : (q11EdgeS002G020082P03U ^ 2) = N3.frac (308294120719180645386129193594786889940081) (98824829150817341994389391230684251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (98824829150817341994389391230684251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98824829150817341994389391230684251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((308294120719180645386129193594786889940081 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 98824829150817341994389391230684251562500) * (98824829150817341994389391230684251562500 : Int) = (311349081752175797817730756094786889940081 : Int) * 98824829150817341994389391230684251562500 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P03U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (311349081752175797817730756094786889940081) (98824829150817341994389391230684251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P03LogArgument = N3.frac (311349081752175797817730756094786889940081) (98824829150817341994389391230684251562500) := rfl
  have hInt23 : (98824829150817341994389391230684251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98824829150817341994389391230684251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311349081752175797817730756094786889940081 : Int) * 98824829150817341994389391230684251562500 = (311349081752175797817730756094786889940081 : Int) * 98824829150817341994389391230684251562500 := rfl
  have hBridge26 : ((q11EdgeS002G020082P03U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P03AtanArgument_exact : q11EdgeS002G020082P03U / q11EdgeS002G020082Y = q11EdgeS002G020082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P03U = N3.frac (555242398164243798759) (314364166454793861250) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (314364166454793861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18616268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (555242398164243798759 : Int) * 251491333163835089 * (18616268750000000 : Int) = (187013269843126911 : Int) * 314364166454793861250 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P03U / q11EdgeS002G020082Y) = N3.frac (187013269843126911) (18616268750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P03AtanArgument = N3.frac (187013269843126911) (18616268750000000) := rfl
  have hInt10 : (18616268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18616268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187013269843126911 : Int) * 18616268750000000 = (187013269843126911 : Int) * 18616268750000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P03U / q11EdgeS002G020082Y) = q11EdgeS002G020082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P03LogK : Int := 2
def q11EdgeS002G020082P03LogDown : Rat := ((108250862481 : Rat) / 137438953472)
def q11EdgeS002G020082P03LogUp : Rat := ((866006899849 : Rat) / 1099511627776)
def q11EdgeS002G020082P03LogY : Rat := ((-29188090991 : Rat) / 245689815953)
theorem q11EdgeS002G020082P03LogK_exact : logRed q11EdgeS002G020082P03LogArgument = q11EdgeS002G020082P03LogK := by
  have hBridge1 : q11EdgeS002G020082P03LogArgument = N3.frac (311349081752175797817730756094786889940081) (98824829150817341994389391230684251562500) := rfl
  have hInt2 : (98824829150817341994389391230684251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42538138737268588386717535960310691448179 : Int) * 311349081752175797817730756094786889940081 + (134017033463150653343124697069554590266993 : Int) * 98824829150817341994389391230684251562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P03LogArgument.num = (311349081752175797817730756094786889940081 : Int) ∧ q11EdgeS002G020082P03LogArgument.den = (98824829150817341994389391230684251562500 : Nat) := N3.canonical hInt2 (-42538138737268588386717535960310691448179) (134017033463150653343124697069554590266993) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 311349081752175797817730756094786889940081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (311349081752175797817730756094786889940081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 311349081752175797817730756094786889940081 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98824829150817341994389391230684251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98824829150817341994389391230684251562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98824829150817341994389391230684251562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98824829150817341994389391230684251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197649658301634683988778782461368503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311349081752175797817730756094786889940081 : Int) * 1 * (197649658301634683988778782461368503125000 : Int) = (311349081752175797817730756094786889940081 : Int) * 98824829150817341994389391230684251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P03LogArgument / pow2z (1 : Int)) = N3.frac (311349081752175797817730756094786889940081) (197649658301634683988778782461368503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197649658301634683988778782461368503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197649658301634683988778782461368503124999 rfl
  have hInt41 : (4 : Int) * 197649658301634683988778782461368503125000 < (311349081752175797817730756094786889940081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143448612049988657498077138438886657320242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G020082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 311349081752175797817730756094786889940081 : Int) - (Nat.log2 98824829150817341994389391230684251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G020082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G020082P03LogDown_exact : rdn (q11EdgeS002G020082P03LogArgument / pow2z q11EdgeS002G020082P03LogK) = q11EdgeS002G020082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogArgument = N3.frac (311349081752175797817730756094786889940081) (98824829150817341994389391230684251562500) := rfl
  have hInt10 : (98824829150817341994389391230684251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311349081752175797817730756094786889940081 : Int) * 1 * (395299316603269367977557564922737006250000 : Int) = (311349081752175797817730756094786889940081 : Int) * 98824829150817341994389391230684251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P03LogArgument / pow2z q11EdgeS002G020082P03LogK) = N3.frac (311349081752175797817730756094786889940081) (395299316603269367977557564922737006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395299316603269367977557564922737006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866006899848 : Int) * 395299316603269367977557564922737006250000 ≤ (311349081752175797817730756094786889940081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267370584777659750578901876255919365289856 rfl
  have hInt18 : (311349081752175797817730756094786889940081 : Int) * 1099511627776 < ((866006899848 : Int)+1) * 395299316603269367977557564922737006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127928731825609617398655688666817640960143 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P03LogArgument / pow2z q11EdgeS002G020082P03LogK)) = N3.frac (866006899848) 1099511627776 := root129_rdn_cert (866006899848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P03LogDown = N3.frac (108250862481) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866006899848 : Int) * 137438953472 = (108250862481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P03LogArgument / pow2z q11EdgeS002G020082P03LogK)) = q11EdgeS002G020082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P03LogUp_exact : rup (q11EdgeS002G020082P03LogArgument / pow2z q11EdgeS002G020082P03LogK) = q11EdgeS002G020082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogArgument = N3.frac (311349081752175797817730756094786889940081) (98824829150817341994389391230684251562500) := rfl
  have hInt10 : (98824829150817341994389391230684251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311349081752175797817730756094786889940081 : Int) * 1 * (395299316603269367977557564922737006250000 : Int) = (311349081752175797817730756094786889940081 : Int) * 98824829150817341994389391230684251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P03LogArgument / pow2z q11EdgeS002G020082P03LogK) = N3.frac (311349081752175797817730756094786889940081) (395299316603269367977557564922737006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395299316603269367977557564922737006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866006899849 : Int)-1) * 395299316603269367977557564922737006250000 < (311349081752175797817730756094786889940081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267370584777659750578901876255919365289855 rfl
  have hInt18 : (311349081752175797817730756094786889940081 : Int) * 1099511627776 ≤ (866006899849 : Int) * 395299316603269367977557564922737006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127928731825609617398655688666817640960144 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P03LogArgument / pow2z q11EdgeS002G020082P03LogK)) = N3.frac (866006899849) 1099511627776 := root129_rup_cert (866006899849 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P03LogUp = N3.frac (866006899849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866006899849 : Int) * 1099511627776 = (866006899849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P03LogArgument / pow2z q11EdgeS002G020082P03LogK)) = q11EdgeS002G020082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P03LogY_exact : logCoordinate q11EdgeS002G020082P03LogDown = q11EdgeS002G020082P03LogY := by
  have hBridge1 : q11EdgeS002G020082P03LogDown = N3.frac (108250862481) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((108250862481 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-29188090991 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P03LogDown - (1 : Rat)) = N3.frac (-29188090991) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((108250862481 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (245689815953 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P03LogDown + (1 : Rat)) = N3.frac (245689815953) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29188090991 : Int) * 137438953472 * (245689815953 : Int) = (-29188090991 : Int) * 137438953472 * (245689815953 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P03LogDown - (1 : Rat)) / (q11EdgeS002G020082P03LogDown + (1 : Rat))) = N3.frac (-29188090991) (245689815953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P03LogDown = ((q11EdgeS002G020082P03LogDown - (1 : Rat)) / (q11EdgeS002G020082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P03LogDown = N3.frac (-29188090991) (245689815953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt23 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29188090991 : Int) * 245689815953 = (-29188090991 : Int) * 245689815953 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P03LogDown = q11EdgeS002G020082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P03LogH0 : Rat := ((2790169217665179476388771823633841541095415042448231340157635993221413885923118033931848032038214154509402319181085932 : Rat) / 2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785)
def q11EdgeS002G020082P03LogH1 : Rat := ((15466020420834481659482467657437542998540221016199765950675490511004773475277412834029154297187 : Rat) / 46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865)
def q11EdgeS002G020082P03LogH2 : Rat := ((153978664281491025849133677480648898360322353876839991096251663080901472 : Rat) / 762124931269646095323954627651930281227400681777781736382328073858634985)
def q11EdgeS002G020082P03LogH3 : Rat := ((364736844622199628427784130052284408821188741295 : Rat) / 2525119028162924863461346857220825449563287122933)
def q11EdgeS002G020082P03LogH4 : Rat := ((671665844194499204539028 : Rat) / 5975985080638882316522691)
def q11EdgeS002G020082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P03LogP1 : Rat := ((851944655698895362081 : Rat) / 60363485663019013298209)
def q11EdgeS002G020082P03LogP2 : Rat := ((725809696373909361746849981248332092650561 : Rat) / 3643750401389501967476690991660642784362607681)
def q11EdgeS002G020082P03LogP3 : Rat := ((618349691880189992743834360750907082304351344971801269102777441 : Rat) / 219949475113894977005470311010658089820317657078724887844827726943329)
def q11EdgeS002G020082P03LogP4 : Rat := ((526799715350386496501878638496851953408131591927074118020234273218888812630453614721 : Rat) / 13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761)
def q11EdgeS002G020082P03LogP5 : Rat := ((448804202116461105682927807782043766981343394834740215545745173177317328225572625358826311362708566794401 : Rat) / 801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049)
def q11EdgeS002G020082P03LogP6 : Rat := ((382356341448325901843618861577403029255836038003626719252569016381880422847376475815216634282544007232230264187308460378508481 : Rat) / 48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241)
theorem q11EdgeS002G020082P03LogH6_exact : hsum (q11EdgeS002G020082P03LogY ^ 2) 6 0 = q11EdgeS002G020082P03LogH6 := by
  have hBridge1 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt2 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge6 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge8 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P03LogH5_exact : hsum (q11EdgeS002G020082P03LogY ^ 2) 5 1 = q11EdgeS002G020082P03LogH5 := by
  have hBridge1 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt2 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge6 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge8 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (851944655698895362081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 60363485663019013298209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH6)) = q11EdgeS002G020082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 5 0 q11EdgeS002G020082P03LogH6 q11EdgeS002G020082P03LogH5 q11EdgeS002G020082P03LogH6_exact hBridge32
theorem q11EdgeS002G020082P03LogH4_exact : hsum (q11EdgeS002G020082P03LogY ^ 2) 4 2 = q11EdgeS002G020082P03LogH4 := by
  have hBridge1 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt2 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge6 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge8 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogH4 = N3.frac (671665844194499204539028) (5975985080638882316522691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663998342293209146280299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (851944655698895362081 : Int) * (1 : Int) * (663998342293209146280299 : Int) = (851944655698895362081 : Int) * 60363485663019013298209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH5) = N3.frac (851944655698895362081) (663998342293209146280299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (663998342293209146280299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5975985080638882316522691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 663998342293209146280299 + (851944655698895362081 : Int) * 9) * (5975985080638882316522691 : Int) = (671665844194499204539028 : Int) * 9 * 663998342293209146280299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH5)) = N3.frac (671665844194499204539028) (5975985080638882316522691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5975985080638882316522691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5975985080638882316522691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (671665844194499204539028 : Int) * 5975985080638882316522691 = (671665844194499204539028 : Int) * 5975985080638882316522691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH5)) = q11EdgeS002G020082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 4 1 q11EdgeS002G020082P03LogH5 q11EdgeS002G020082P03LogH4 q11EdgeS002G020082P03LogH5_exact hBridge32
theorem q11EdgeS002G020082P03LogH3_exact : hsum (q11EdgeS002G020082P03LogY ^ 2) 3 3 = q11EdgeS002G020082P03LogH3 := by
  have hBridge1 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt2 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge6 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge8 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogH3 = N3.frac (364736844622199628427784130052284408821188741295) (2525119028162924863461346857220825449563287122933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P03LogH4 = N3.frac (671665844194499204539028) (5975985080638882316522691) := rfl
  have hInt19 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5975985080638882316522691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (360731289737560694780192408174403635651898160419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (851944655698895362081 : Int) * (671665844194499204539028 : Int) * (360731289737560694780192408174403635651898160419 : Int) = (572222126376990521084531696840110452755797268 : Int) * 60363485663019013298209 * 5975985080638882316522691 := rfl
  have hBridge23 : ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH4) = N3.frac (572222126376990521084531696840110452755797268) (360731289737560694780192408174403635651898160419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (360731289737560694780192408174403635651898160419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2525119028162924863461346857220825449563287122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 360731289737560694780192408174403635651898160419 + (572222126376990521084531696840110452755797268 : Int) * 7) * (2525119028162924863461346857220825449563287122933 : Int) = (364736844622199628427784130052284408821188741295 : Int) * 7 * 360731289737560694780192408174403635651898160419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH4)) = N3.frac (364736844622199628427784130052284408821188741295) (2525119028162924863461346857220825449563287122933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2525119028162924863461346857220825449563287122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2525119028162924863461346857220825449563287122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364736844622199628427784130052284408821188741295 : Int) * 2525119028162924863461346857220825449563287122933 = (364736844622199628427784130052284408821188741295 : Int) * 2525119028162924863461346857220825449563287122933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH4)) = q11EdgeS002G020082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 3 2 q11EdgeS002G020082P03LogH4 q11EdgeS002G020082P03LogH3 q11EdgeS002G020082P03LogH4_exact hBridge32
theorem q11EdgeS002G020082P03LogH2_exact : hsum (q11EdgeS002G020082P03LogY ^ 2) 2 4 = q11EdgeS002G020082P03LogH2 := by
  have hBridge1 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt2 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge6 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge8 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogH2 = N3.frac (153978664281491025849133677480648898360322353876839991096251663080901472) (762124931269646095323954627651930281227400681777781736382328073858634985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P03LogH3 = N3.frac (364736844622199628427784130052284408821188741295) (2525119028162924863461346857220825449563287122933) := rfl
  have hInt19 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2525119028162924863461346857220825449563287122933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152424986253929219064790925530386056245480136355556347276465614771726997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (851944655698895362081 : Int) * (364736844622199628427784130052284408821188741295 : Int) * (152424986253929219064790925530386056245480136355556347276465614771726997 : Int) = (310735605512361356868550390052568422968443504256728763957209661834895 : Int) * 60363485663019013298209 * 2525119028162924863461346857220825449563287122933 := rfl
  have hBridge23 : ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH3) = N3.frac (310735605512361356868550390052568422968443504256728763957209661834895) (152424986253929219064790925530386056245480136355556347276465614771726997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152424986253929219064790925530386056245480136355556347276465614771726997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (762124931269646095323954627651930281227400681777781736382328073858634985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152424986253929219064790925530386056245480136355556347276465614771726997 + (310735605512361356868550390052568422968443504256728763957209661834895 : Int) * 5) * (762124931269646095323954627651930281227400681777781736382328073858634985 : Int) = (153978664281491025849133677480648898360322353876839991096251663080901472 : Int) * 5 * 152424986253929219064790925530386056245480136355556347276465614771726997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH3)) = N3.frac (153978664281491025849133677480648898360322353876839991096251663080901472) (762124931269646095323954627651930281227400681777781736382328073858634985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (762124931269646095323954627651930281227400681777781736382328073858634985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (762124931269646095323954627651930281227400681777781736382328073858634985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153978664281491025849133677480648898360322353876839991096251663080901472 : Int) * 762124931269646095323954627651930281227400681777781736382328073858634985 = (153978664281491025849133677480648898360322353876839991096251663080901472 : Int) * 762124931269646095323954627651930281227400681777781736382328073858634985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH3)) = q11EdgeS002G020082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 2 3 q11EdgeS002G020082P03LogH3 q11EdgeS002G020082P03LogH2 q11EdgeS002G020082P03LogH3_exact hBridge32
theorem q11EdgeS002G020082P03LogH1_exact : hsum (q11EdgeS002G020082P03LogY ^ 2) 1 5 = q11EdgeS002G020082P03LogH1 := by
  have hBridge1 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt2 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge6 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge8 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogH1 = N3.frac (15466020420834481659482467657437542998540221016199765950675490511004773475277412834029154297187) (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P03LogH2 = N3.frac (153978664281491025849133677480648898360322353876839991096251663080901472) (762124931269646095323954627651930281227400681777781736382328073858634985) := rfl
  have hInt19 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (762124931269646095323954627651930281227400681777781736382328073858634985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (851944655698895362081 : Int) * (153978664281491025849133677480648898360322353876839991096251663080901472 : Int) * (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 : Int) = (131181300126270669228397685127515106892724081152763617421331494553950463842857214269325883232 : Int) * 60363485663019013298209 * 762124931269646095323954627651930281227400681777781736382328073858634985 := rfl
  have hBridge23 : ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH2) = N3.frac (131181300126270669228397685127515106892724081152763617421331494553950463842857214269325883232) (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 + (131181300126270669228397685127515106892724081152763617421331494553950463842857214269325883232 : Int) * 3) * (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 : Int) = (15466020420834481659482467657437542998540221016199765950675490511004773475277412834029154297187 : Int) * 3 * 46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH2)) = N3.frac (15466020420834481659482467657437542998540221016199765950675490511004773475277412834029154297187) (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15466020420834481659482467657437542998540221016199765950675490511004773475277412834029154297187 : Int) * 46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 = (15466020420834481659482467657437542998540221016199765950675490511004773475277412834029154297187 : Int) * 46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH2)) = q11EdgeS002G020082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 1 4 q11EdgeS002G020082P03LogH2 q11EdgeS002G020082P03LogH1 q11EdgeS002G020082P03LogH2_exact hBridge32
theorem q11EdgeS002G020082P03LogH0_exact : hsum (q11EdgeS002G020082P03LogY ^ 2) 0 6 = q11EdgeS002G020082P03LogH0 := by
  have hBridge1 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt2 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge6 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge8 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P03LogH0 = N3.frac (2790169217665179476388771823633841541095415042448231340157635993221413885923118033931848032038214154509402319181085932) (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P03LogH1 = N3.frac (15466020420834481659482467657437542998540221016199765950675490511004773475277412834029154297187) (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865) := rfl
  have hInt19 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (851944655698895362081 : Int) * (15466020420834481659482467657437542998540221016199765950675490511004773475277412834029154297187 : Int) * (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 : Int) = (13176193442459917231462873442538238734455197583877833235487678971078537568969327379302932262218468336127725444766147 : Int) * 60363485663019013298209 * 46004517362124632970762209916930083674942490805141006999762477049352469034303666859279485241865 := rfl
  have hBridge23 : ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH1) = N3.frac (13176193442459917231462873442538238734455197583877833235487678971078537568969327379302932262218468336127725444766147) (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 + (13176193442459917231462873442538238734455197583877833235487678971078537568969327379302932262218468336127725444766147 : Int) * 1) * (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 : Int) = (2790169217665179476388771823633841541095415042448231340157635993221413885923118033931848032038214154509402319181085932 : Int) * 1 * 2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH1)) = N3.frac (2790169217665179476388771823633841541095415042448231340157635993221413885923118033931848032038214154509402319181085932) (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2790169217665179476388771823633841541095415042448231340157635993221413885923118033931848032038214154509402319181085932 : Int) * 2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 = (2790169217665179476388771823633841541095415042448231340157635993221413885923118033931848032038214154509402319181085932 : Int) * 2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P03LogY ^ 2) * q11EdgeS002G020082P03LogH1)) = q11EdgeS002G020082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 0 5 q11EdgeS002G020082P03LogH1 q11EdgeS002G020082P03LogH0 q11EdgeS002G020082P03LogH1_exact hBridge32
theorem q11EdgeS002G020082P03LogP0_exact : (q11EdgeS002G020082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P03LogP0 := by
  have hBridge1 : q11EdgeS002G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P03LogP1_exact : (q11EdgeS002G020082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P03LogP1 := by
  have hBridge1 : q11EdgeS002G020082P03LogP1 = N3.frac (851944655698895362081) (60363485663019013298209) := rfl
  have hBridge2 : q11EdgeS002G020082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt4 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge8 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge10 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (851944655698895362081 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 1 * 60363485663019013298209 := rfl
  have hBridge15 : (q11EdgeS002G020082P03LogP0 * (q11EdgeS002G020082P03LogY ^ 2)) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (851944655698895362081 : Int) * 60363485663019013298209 = (851944655698895362081 : Int) * 60363485663019013298209 := rfl
  have hBridge19 : (q11EdgeS002G020082P03LogP0 * (q11EdgeS002G020082P03LogY ^ 2)) = q11EdgeS002G020082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 0 q11EdgeS002G020082P03LogP0 q11EdgeS002G020082P03LogP1 q11EdgeS002G020082P03LogP0_exact hBridge19
theorem q11EdgeS002G020082P03LogP2_exact : (q11EdgeS002G020082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P03LogP2 := by
  have hBridge1 : q11EdgeS002G020082P03LogP2 = N3.frac (725809696373909361746849981248332092650561) (3643750401389501967476690991660642784362607681) := rfl
  have hBridge2 : q11EdgeS002G020082P03LogP1 = N3.frac (851944655698895362081) (60363485663019013298209) := rfl
  have hBridge3 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt4 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge8 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge10 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge9.trans hBridge8
  have hInt11 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3643750401389501967476690991660642784362607681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (851944655698895362081 : Int) * (851944655698895362081 : Int) * (3643750401389501967476690991660642784362607681 : Int) = (725809696373909361746849981248332092650561 : Int) * 60363485663019013298209 * 60363485663019013298209 := rfl
  have hBridge15 : (q11EdgeS002G020082P03LogP1 * (q11EdgeS002G020082P03LogY ^ 2)) = N3.frac (725809696373909361746849981248332092650561) (3643750401389501967476690991660642784362607681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3643750401389501967476690991660642784362607681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3643750401389501967476690991660642784362607681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (725809696373909361746849981248332092650561 : Int) * 3643750401389501967476690991660642784362607681 = (725809696373909361746849981248332092650561 : Int) * 3643750401389501967476690991660642784362607681 := rfl
  have hBridge19 : (q11EdgeS002G020082P03LogP1 * (q11EdgeS002G020082P03LogY ^ 2)) = q11EdgeS002G020082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 1 q11EdgeS002G020082P03LogP1 q11EdgeS002G020082P03LogP2 q11EdgeS002G020082P03LogP1_exact hBridge19
theorem q11EdgeS002G020082P03LogP3_exact : (q11EdgeS002G020082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P03LogP3 := by
  have hBridge1 : q11EdgeS002G020082P03LogP3 = N3.frac (618349691880189992743834360750907082304351344971801269102777441) (219949475113894977005470311010658089820317657078724887844827726943329) := rfl
  have hBridge2 : q11EdgeS002G020082P03LogP2 = N3.frac (725809696373909361746849981248332092650561) (3643750401389501967476690991660642784362607681) := rfl
  have hBridge3 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt4 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge8 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge10 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge9.trans hBridge8
  have hInt11 : (3643750401389501967476690991660642784362607681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219949475113894977005470311010658089820317657078724887844827726943329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (725809696373909361746849981248332092650561 : Int) * (851944655698895362081 : Int) * (219949475113894977005470311010658089820317657078724887844827726943329 : Int) = (618349691880189992743834360750907082304351344971801269102777441 : Int) * 3643750401389501967476690991660642784362607681 * 60363485663019013298209 := rfl
  have hBridge15 : (q11EdgeS002G020082P03LogP2 * (q11EdgeS002G020082P03LogY ^ 2)) = N3.frac (618349691880189992743834360750907082304351344971801269102777441) (219949475113894977005470311010658089820317657078724887844827726943329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219949475113894977005470311010658089820317657078724887844827726943329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219949475113894977005470311010658089820317657078724887844827726943329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (618349691880189992743834360750907082304351344971801269102777441 : Int) * 219949475113894977005470311010658089820317657078724887844827726943329 = (618349691880189992743834360750907082304351344971801269102777441 : Int) * 219949475113894977005470311010658089820317657078724887844827726943329 := rfl
  have hBridge19 : (q11EdgeS002G020082P03LogP2 * (q11EdgeS002G020082P03LogY ^ 2)) = q11EdgeS002G020082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 2 q11EdgeS002G020082P03LogP2 q11EdgeS002G020082P03LogP3 q11EdgeS002G020082P03LogP2_exact hBridge19
theorem q11EdgeS002G020082P03LogP4_exact : (q11EdgeS002G020082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P03LogP4 := by
  have hBridge1 : q11EdgeS002G020082P03LogP4 = N3.frac (526799715350386496501878638496851953408131591927074118020234273218888812630453614721) (13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761) := rfl
  have hBridge2 : q11EdgeS002G020082P03LogP3 = N3.frac (618349691880189992743834360750907082304351344971801269102777441) (219949475113894977005470311010658089820317657078724887844827726943329) := rfl
  have hBridge3 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt4 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge8 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge10 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge9.trans hBridge8
  have hInt11 : (219949475113894977005470311010658089820317657078724887844827726943329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (618349691880189992743834360750907082304351344971801269102777441 : Int) * (851944655698895362081 : Int) * (13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761 : Int) = (526799715350386496501878638496851953408131591927074118020234273218888812630453614721 : Int) * 219949475113894977005470311010658089820317657078724887844827726943329 * 60363485663019013298209 := rfl
  have hBridge15 : (q11EdgeS002G020082P03LogP3 * (q11EdgeS002G020082P03LogY ^ 2)) = N3.frac (526799715350386496501878638496851953408131591927074118020234273218888812630453614721) (13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (526799715350386496501878638496851953408131591927074118020234273218888812630453614721 : Int) * 13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761 = (526799715350386496501878638496851953408131591927074118020234273218888812630453614721 : Int) * 13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761 := rfl
  have hBridge19 : (q11EdgeS002G020082P03LogP3 * (q11EdgeS002G020082P03LogY ^ 2)) = q11EdgeS002G020082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 3 q11EdgeS002G020082P03LogP3 q11EdgeS002G020082P03LogP4 q11EdgeS002G020082P03LogP3_exact hBridge19
theorem q11EdgeS002G020082P03LogP5_exact : (q11EdgeS002G020082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P03LogP5 := by
  have hBridge1 : q11EdgeS002G020082P03LogP5 = N3.frac (448804202116461105682927807782043766981343394834740215545745173177317328225572625358826311362708566794401) (801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049) := rfl
  have hBridge2 : q11EdgeS002G020082P03LogP4 = N3.frac (526799715350386496501878638496851953408131591927074118020234273218888812630453614721) (13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761) := rfl
  have hBridge3 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt4 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge8 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge10 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge9.trans hBridge8
  have hInt11 : (13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (526799715350386496501878638496851953408131591927074118020234273218888812630453614721 : Int) * (851944655698895362081 : Int) * (801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049 : Int) = (448804202116461105682927807782043766981343394834740215545745173177317328225572625358826311362708566794401 : Int) * 13276916987626156701518675300701322849911252757616452236583687460130582693882732138320197761 * 60363485663019013298209 := rfl
  have hBridge15 : (q11EdgeS002G020082P03LogP4 * (q11EdgeS002G020082P03LogY ^ 2)) = N3.frac (448804202116461105682927807782043766981343394834740215545745173177317328225572625358826311362708566794401) (801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (448804202116461105682927807782043766981343394834740215545745173177317328225572625358826311362708566794401 : Int) * 801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049 = (448804202116461105682927807782043766981343394834740215545745173177317328225572625358826311362708566794401 : Int) * 801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049 := rfl
  have hBridge19 : (q11EdgeS002G020082P03LogP4 * (q11EdgeS002G020082P03LogY ^ 2)) = q11EdgeS002G020082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 4 q11EdgeS002G020082P03LogP4 q11EdgeS002G020082P03LogP5 q11EdgeS002G020082P03LogP4_exact hBridge19
theorem q11EdgeS002G020082P03LogP6_exact : (q11EdgeS002G020082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P03LogP6 := by
  have hBridge1 : q11EdgeS002G020082P03LogP6 = N3.frac (382356341448325901843618861577403029255836038003626719252569016381880422847376475815216634282544007232230264187308460378508481) (48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241) := rfl
  have hBridge2 : q11EdgeS002G020082P03LogP5 = N3.frac (448804202116461105682927807782043766981343394834740215545745173177317328225572625358826311362708566794401) (801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049) := rfl
  have hBridge3 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hInt4 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge8 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge10 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge9.trans hBridge8
  have hInt11 : (801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (448804202116461105682927807782043766981343394834740215545745173177317328225572625358826311362708566794401 : Int) * (851944655698895362081 : Int) * (48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241 : Int) = (382356341448325901843618861577403029255836038003626719252569016381880422847376475815216634282544007232230264187308460378508481 : Int) * 801440988231665096437895800921011054072427083654936077033809037301684083219090535801600317395669750699357747110049 * 60363485663019013298209 := rfl
  have hBridge15 : (q11EdgeS002G020082P03LogP5 * (q11EdgeS002G020082P03LogY ^ 2)) = N3.frac (382356341448325901843618861577403029255836038003626719252569016381880422847376475815216634282544007232230264187308460378508481) (48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (382356341448325901843618861577403029255836038003626719252569016381880422847376475815216634282544007232230264187308460378508481 : Int) * 48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241 = (382356341448325901843618861577403029255836038003626719252569016381880422847376475815216634282544007232230264187308460378508481 : Int) * 48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241 := rfl
  have hBridge19 : (q11EdgeS002G020082P03LogP5 * (q11EdgeS002G020082P03LogY ^ 2)) = q11EdgeS002G020082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03LogY ^ 2) 5 q11EdgeS002G020082P03LogP5 q11EdgeS002G020082P03LogP6 q11EdgeS002G020082P03LogP5_exact hBridge19
def q11EdgeS002G020082P03LogPositive : QI := ⟨((1261761997571 : Rat) / 1099511627776), ((1261761997577 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082P03LogPositive_exact : logPos q11EdgeS002G020082P03LogArgument q11EdgeS002G020082P03LogK = q11EdgeS002G020082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P03LogArgument q11EdgeS002G020082P03LogK q11EdgeS002G020082P03LogDown q11EdgeS002G020082P03LogUp q11EdgeS002G020082P03LogY q11EdgeS002G020082P03LogH0 q11EdgeS002G020082P03LogP6 q11EdgeS002G020082P03LogPositive
    q11EdgeS002G020082P03LogDown_exact q11EdgeS002G020082P03LogUp_exact q11EdgeS002G020082P03LogY_exact q11EdgeS002G020082P03LogH0_exact q11EdgeS002G020082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P03LogDown = N3.frac (108250862481) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G020082P03LogUp = N3.frac (866006899849) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P03LogY = N3.frac (-29188090991) (245689815953) := rfl
  have hBridge7 : q11EdgeS002G020082P03LogH0 = N3.frac (2790169217665179476388771823633841541095415042448231340157635993221413885923118033931848032038214154509402319181085932) (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785) := rfl
  have hBridge8 : q11EdgeS002G020082P03LogP6 = N3.frac (382356341448325901843618861577403029255836038003626719252569016381880422847376475815216634282544007232230264187308460378508481) (48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (108250862481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108250862480 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (245689815953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245689815952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29188090991 : Int) * 1 < (0 : Int) * 245689815953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29188090990 rfl
  have hBridge16 : q11EdgeS002G020082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082P03LogY) = N3.frac (29188090991) (245689815953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29188090991) (245689815953))
  have hInt18 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29188090991 : Int) * (2790169217665179476388771823633841541095415042448231340157635993221413885923118033931848032038214154509402319181085932 : Int) * (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 : Int) = (-81439713005498543129181208078961571168368640071889103763538951653603287711994863204835805851915677930964567857283960789406038612 : Int) * 245689815953 * 2776993024222719559157308950191303302360959844864353506922148314250335348354148706552545099775995686173274593736319785 := rfl
  have hBridge22 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0) = N3.frac (-81439713005498543129181208078961571168368640071889103763538951653603287711994863204835805851915677930964567857283960789406038612) (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-81439713005498543129181208078961571168368640071889103763538951653603287711994863204835805851915677930964567857283960789406038612 : Int) * (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 : Int) = (-162879426010997086258362416157923142336737280143778207527077903307206575423989726409671611703831355861929135714567921578812077224 : Int) * 1 * 682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) = N3.frac (-162879426010997086258362416157923142336737280143778207527077903307206575423989726409671611703831355861929135714567921578812077224) (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11885925801327342483085944022574515879939417498774992028198260618365172124503886436937033329686293360699118052265212097750893622389334448142330350673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29188090991 : Int) * (382356341448325901843618861577403029255836038003626719252569016381880422847376475815216634282544007232230264187308460378508481 : Int) * (11885925801327342483085944022574515879939417498774992028198260618365172124503886436937033329686293360699118052265212097750893622389334448142330350673 : Int) = (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671 : Int) * 245689815953 * 48377771602877905807952599856838543414476850107842500005237734878727515770552246569931042312608725912317538510200750069878064769577602241 := rfl
  have hBridge32 : ((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) = N3.frac (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671) (11885925801327342483085944022574515879939417498774992028198260618365172124503886436937033329686293360699118052265212097750893622389334448142330350673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (245689815953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29188090991 : Int) * (-29188090991 : Int) * (60363485663019013298209 : Int) = (851944655698895362081 : Int) * 245689815953 * 245689815953 := rfl
  have hBridge37 : (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) = N3.frac (851944655698895362081) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082P03LogY ^ 2) = (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogY) := pow_two q11EdgeS002G020082P03LogY
  have hBridge39 : (q11EdgeS002G020082P03LogY ^ 2) = N3.frac (851944655698895362081) (60363485663019013298209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 60363485663019013298209 - (851944655698895362081 : Int) * 1) * (60363485663019013298209 : Int) = (59511541007320117936128 : Int) * 1 * 60363485663019013298209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2)) = N3.frac (59511541007320117936128) (60363485663019013298209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11885925801327342483085944022574515879939417498774992028198260618365172124503886436937033329686293360699118052265212097750893622389334448142330350673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (60363485663019013298209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11718172881606901152711042808963399966099903969306244477181966792532009950655942471716488935343178317681796814552593422068992399135864233249489289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59511541007320117936128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671 : Int) * 60363485663019013298209 * (11718172881606901152711042808963399966099903969306244477181966792532009950655942471716488935343178317681796814552593422068992399135864233249489289216 : Int) = (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671 : Int) * 11885925801327342483085944022574515879939417498774992028198260618365172124503886436937033329686293360699118052265212097750893622389334448142330350673 * (59511541007320117936128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))) = N3.frac (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671) (11718172881606901152711042808963399966099903969306244477181966792532009950655942471716488935343178317681796814552593422068992399135864233249489289216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11718172881606901152711042808963399966099903969306244477181966792532009950655942471716488935343178317681796814552593422068992399135864233249489289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671 : Int) * (5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608 : Int) = (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671 : Int) * 1 * 11718172881606901152711042808963399966099903969306244477181966792532009950655942471716488935343178317681796814552593422068992399135864233249489289216 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2)))) = N3.frac (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671) (5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G020082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G020082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G020082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((866006899849 : Int) * 137438953472 - (108250862481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G020082P03LogUp - q11EdgeS002G020082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866006899848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (108250862481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (866006899848 : Int) = (1 : Int) * 1099511627776 * (108250862481 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082P03LogUp - q11EdgeS002G020082P03LogDown) / q11EdgeS002G020082P03LogDown) = N3.frac (1) (866006899848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-162879426010997086258362416157923142336737280143778207527077903307206575423989726409671611703831355861929135714567921578812077224 : Int) * 5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608 - (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671 : Int) * 682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105) * (2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080 : Int) = (-538511424465530927871816634938188469762264478011947729173787266654671558947420282126267459091913976751750558240146585998843771706876162625769959701039 : Int) * 682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 * 5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) = N3.frac (-538511424465530927871816634938188469762264478011947729173787266654671558947420282126267459091913976751750558240146585998843771706876162625769959701039) (2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (215124919863636824788749288628144692752288009080071645913842068439713660764815228062193309789043600669264401130807326674297431643834482660343808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-538511424465530927871816634938188469762264478011947729173787266654671558947420282126267459091913976751750558240146585998843771706876162625769959701039 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080) * (215124919863636824788749288628144692752288009080071645913842068439713660764815228062193309789043600669264401130807326674297431643834482660343808000000000000000000000 : Int) = (246870011882915964985242032440709987076754650506978600820363693844893110978480645646036322648886921924314605734157043618478106768088862056867592222688051878032970497 : Int) * 2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) + ((q11EdgeS002G020082P03LogK : Rat) * L2.lo)) = N3.frac (246870011882915964985242032440709987076754650506978600820363693844893110978480645646036322648886921924314605734157043618478106768088862056867592222688051878032970497) (215124919863636824788749288628144692752288009080071645913842068439713660764815228062193309789043600669264401130807326674297431643834482660343808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-162879426010997086258362416157923142336737280143778207527077903307206575423989726409671611703831355861929135714567921578812077224 : Int) * 5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608 + (11160251685179601147633681984445073407398377295026790669542795960661695385750779881727454023815664486056099018963128008912023844293194671 : Int) * 682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105) * (2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080 : Int) = (-538511424456937534074228342054510534634241771488250978656616637839123606057710776679239358582983837153412496585883389754242163140013904265664199804369 : Int) * 682278905024044839370492531747260952498265334657146445366032730827534098905660937176887810687696401663233781802407254588202530105 * 5859086440803450576355521404481699983049951984653122238590983396266004975327971235858244467671589158840898407276296711034496199567932116624744644608 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) = N3.frac (-538511424456937534074228342054510534634241771488250978656616637839123606057710776679239358582983837153412496585883389754242163140013904265664199804369) (2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866006899848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (83546232581826980440625027434276092350897463484868594883612170650459700574121071326126819261243030598286884696347193842528927290135328329649136599040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-538511424456937534074228342054510534634241771488250978656616637839123606057710776679239358582983837153412496585883389754242163140013904265664199804369 : Int) * 866006899848 + (1 : Int) * 2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080) * (83546232581826980440625027434276092350897463484868594883612170650459700574121071326126819261243030598286884696347193842528927290135328329649136599040 : Int) = (-19944867572382694987643717601072938693407580753768707551592124385629112608617441770963609392310036973946481097757970185187775948641519884268207220867 : Int) * 2255748279709328471896875740725454493474231514091452061857528607562411915501268925805424120053561826153745886801374233748281036833653864900526688174080 * 866006899848 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) + ((q11EdgeS002G020082P03LogUp - q11EdgeS002G020082P03LogDown) / q11EdgeS002G020082P03LogDown)) = N3.frac (-19944867572382694987643717601072938693407580753768707551592124385629112608617441770963609392310036973946481097757970185187775948641519884268207220867) (83546232581826980440625027434276092350897463484868594883612170650459700574121071326126819261243030598286884696347193842528927290135328329649136599040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (83546232581826980440625027434276092350897463484868594883612170650459700574121071326126819261243030598286884696347193842528927290135328329649136599040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7967589624579141658842566245486840472306963299261912811623780312581987435733897335636789251446059284046829671511382469418423394216091950383104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19944867572382694987643717601072938693407580753768707551592124385629112608617441770963609392310036973946481097757970185187775948641519884268207220867 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 83546232581826980440625027434276092350897463484868594883612170650459700574121071326126819261243030598286884696347193842528927290135328329649136599040) * (7967589624579141658842566245486840472306963299261912811623780312581987435733897335636789251446059284046829671511382469418423394216091950383104000000000000000000000 : Int) = (9143333773480885372209899515060625910137333316243840915559433752137271775182715615218680558061027691960891218763927446803249449877256253629065798428396912293625069 : Int) * 83546232581826980440625027434276092350897463484868594883612170650459700574121071326126819261243030598286884696347193842528927290135328329649136599040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) + ((q11EdgeS002G020082P03LogUp - q11EdgeS002G020082P03LogDown) / q11EdgeS002G020082P03LogDown)) + ((q11EdgeS002G020082P03LogK : Rat) * L2.hi)) = N3.frac (9143333773480885372209899515060625910137333316243840915559433752137271775182715615218680558061027691960891218763927446803249449877256253629065798428396912293625069) (7967589624579141658842566245486840472306963299261912811623780312581987435733897335636789251446059284046829671511382469418423394216091950383104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (215124919863636824788749288628144692752288009080071645913842068439713660764815228062193309789043600669264401130807326674297431643834482660343808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1261761997571 : Int) * 215124919863636824788749288628144692752288009080071645913842068439713660764815228062193309789043600669264401130807326674297431643834482660343808000000000000000000000 ≤ (246870011882915964985242032440709987076754650506978600820363693844893110978480645646036322648886921924314605734157043618478106768088862056867592222688051878032970497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21698416013254400066554361153465412724238999549845953822932722807561009111878255123113449495891149928190779684816830480684205155244316748647430682365208153053724672 rfl
  have hInt115 : (246870011882915964985242032440709987076754650506978600820363693844893110978480645646036322648886921924314605734157043618478106768088862056867592222688051878032970497 : Int) * 1099511627776 < ((1261761997571 : Int)+1) * 215124919863636824788749288628144692752288009080071645913842068439713660764815228062193309789043600669264401130807326674297431643834482660343808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193426503850382424722194927474679280028049009530225692090909345632152651652936972939079860293152450741073621445990496193613226488590165911696377317634791846946275327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) + ((q11EdgeS002G020082P03LogK : Rat) * L2.lo))) = N3.frac (1261761997571) 1099511627776 := root129_rdn_cert (1261761997571 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7967589624579141658842566245486840472306963299261912811623780312581987435733897335636789251446059284046829671511382469418423394216091950383104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1261761997577 : Int)-1) * 7967589624579141658842566245486840472306963299261912811623780312581987435733897335636789251446059284046829671511382469418423394216091950383104000000000000000000000 < (9143333773480885372209899515060625910137333316243840915559433752137271775182715615218680558061027691960891218763927446803249449877256253629065798428396912293625069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4455049455499560142115592821623532719911111591975531097256855343112540120405400697139127083083617818760538070666817378092242908890461816859887618176005284030316543 rfl
  have hInt119 : (9143333773480885372209899515060625910137333316243840915559433752137271775182715615218680558061027691960891218763927446803249449877256253629065798428396912293625069 : Int) * 1099511627776 ≤ (1261761997577 : Int) * 7967589624579141658842566245486840472306963299261912811623780312581987435733897335636789251446059284046829671511382469418423394216091950383104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3512540169079581516726973423863307752395851707286381714366924969469447315328496638497662168362441465286291600844565091326180485325630133523216381823994715969683456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) + ((q11EdgeS002G020082P03LogUp - q11EdgeS002G020082P03LogDown) / q11EdgeS002G020082P03LogDown)) + ((q11EdgeS002G020082P03LogK : Rat) * L2.hi))) = N3.frac (1261761997577) 1099511627776 := root129_rup_cert (1261761997577 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082P03LogPositive.lo = N3.frac (1261761997571) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G020082P03LogPositive.hi = N3.frac (1261761997577) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1261761997571 : Int) * 1099511627776 = (1261761997571 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) + ((q11EdgeS002G020082P03LogK : Rat) * L2.lo))) = q11EdgeS002G020082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1261761997577 : Int) * 1099511627776 = (1261761997577 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082P03LogY * q11EdgeS002G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082P03LogY) * q11EdgeS002G020082P03LogP6) / ((1 : Rat) - (q11EdgeS002G020082P03LogY ^ 2))))) + ((q11EdgeS002G020082P03LogUp - q11EdgeS002G020082P03LogDown) / q11EdgeS002G020082P03LogDown)) + ((q11EdgeS002G020082P03LogK : Rat) * L2.hi))) = q11EdgeS002G020082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082P03LogValue : QI := ⟨((1261761997571 : Rat) / 1099511627776), ((1261761997577 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082P03LogValue_exact : logI q11EdgeS002G020082P03LogArgument = q11EdgeS002G020082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P03LogArgument q11EdgeS002G020082P03LogK q11EdgeS002G020082P03LogPositive q11EdgeS002G020082P03LogValue q11EdgeS002G020082P03LogK_exact q11EdgeS002G020082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P03LogArgument = N3.frac (311349081752175797817730756094786889940081) (98824829150817341994389391230684251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98824829150817341994389391230684251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98824829150817341994389391230684251562499 rfl
  have hInt7 : (0 : Int) * 98824829150817341994389391230684251562500 < (311349081752175797817730756094786889940081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311349081752175797817730756094786889940080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P03LogPositive.lo = N3.frac (1261761997571) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082P03LogPositive.hi = N3.frac (1261761997577) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G020082P03LogValue.lo = N3.frac (1261761997571) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082P03LogValue.hi = N3.frac (1261761997577) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1261761997571 : Int) * 1099511627776 = (1261761997571 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082P03LogPositive.lo = q11EdgeS002G020082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1261761997577 : Int) * 1099511627776 = (1261761997577 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G020082P03LogPositive.hi = q11EdgeS002G020082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P03AtanMagnitude : Rat := ((187013269843126911 : Rat) / 18616268750000000)
def q11EdgeS002G020082P03AtanReduced : Rat := ((18616268750000000 : Rat) / 187013269843126911)
def q11EdgeS002G020082P03AtanRatio : Rat := ((18616268750000000 : Rat) / 187013269843126911)
def q11EdgeS002G020082P03AtanDown : Rat := ((109451077849 : Rat) / 1099511627776)
def q11EdgeS002G020082P03AtanUp : Rat := ((54725538925 : Rat) / 549755813888)
def q11EdgeS002G020082P03AtanIndex : Nat := 0
theorem q11EdgeS002G020082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P03AtanArgument = q11EdgeS002G020082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P03AtanArgument = N3.frac (187013269843126911) (18616268750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18616268750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18616268749999999 rfl
  have hInt5 : (0 : Int) * 18616268750000000 ≤ (187013269843126911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187013269843126911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P03AtanMagnitude = N3.frac (187013269843126911) (18616268750000000) := rfl
  have hInt8 : (18616268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18616268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187013269843126911 : Int) * 18616268750000000 = (187013269843126911 : Int) * 18616268750000000 := rfl
  have hBridge11 : q11EdgeS002G020082P03AtanArgument = q11EdgeS002G020082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P03AtanMagnitude = q11EdgeS002G020082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P03AtanMagnitude = N3.frac (187013269843126911) (18616268750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18616268750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18616268749999999 rfl
  have hInt5 : (1 : Int) * 18616268750000000 < (187013269843126911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168397001093126910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18616268750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18616268750000000 * (187013269843126911 : Int) = (18616268750000000 : Int) * 1 * (187013269843126911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P03AtanMagnitude) = N3.frac (18616268750000000) (187013269843126911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P03AtanReduced = N3.frac (18616268750000000) (187013269843126911) := rfl
  have hInt14 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18616268750000000 : Int) * 187013269843126911 = (18616268750000000 : Int) * 187013269843126911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P03AtanMagnitude) = q11EdgeS002G020082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P03AtanIndex_exact : atIdx q11EdgeS002G020082P03AtanReduced = q11EdgeS002G020082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P03AtanReduced = N3.frac (18616268750000000) (187013269843126911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187013269843126911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187013269843126910 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18616268750000000 : Int) * 8 < (1 : Int) * 187013269843126911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38083119843126910 rfl
  have hBridge13 : q11EdgeS002G020082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082P03AtanIndex]
theorem q11EdgeS002G020082P03AtanRatio_exact : (q11EdgeS002G020082P03AtanReduced - (q11EdgeS002G020082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P03AtanReduced * ((q11EdgeS002G020082P03AtanIndex : Rat) / 4)) = q11EdgeS002G020082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P03AtanReduced = N3.frac (18616268750000000) (187013269843126911) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18616268750000000 : Int) * 1 - (0 : Int) * 187013269843126911) * (187013269843126911 : Int) = (18616268750000000 : Int) * 187013269843126911 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082P03AtanReduced - ((q11EdgeS002G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (18616268750000000) (187013269843126911) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18616268750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187013269843126911 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082P03AtanReduced * ((q11EdgeS002G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P03AtanReduced * ((q11EdgeS002G020082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18616268750000000 : Int) * 1 * (187013269843126911 : Int) = (18616268750000000 : Int) * 187013269843126911 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P03AtanReduced - ((q11EdgeS002G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P03AtanReduced * ((q11EdgeS002G020082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18616268750000000) (187013269843126911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P03AtanRatio = N3.frac (18616268750000000) (187013269843126911) := rfl
  have hInt35 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187013269843126911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18616268750000000 : Int) * 187013269843126911 = (18616268750000000 : Int) * 187013269843126911 := rfl
  have hBridge38 : ((q11EdgeS002G020082P03AtanReduced - ((q11EdgeS002G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P03AtanReduced * ((q11EdgeS002G020082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P03AtanDown_exact : rdn q11EdgeS002G020082P03AtanRatio = q11EdgeS002G020082P03AtanDown := by
  have hBridge1 : q11EdgeS002G020082P03AtanRatio = N3.frac (18616268750000000) (187013269843126911) := rfl
  have hInt2 : 0 < (187013269843126911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109451077849 : Int) * 187013269843126911 ≤ (18616268750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31853246552105561 rfl
  have hInt4 : (18616268750000000 : Int) * 1099511627776 < ((109451077849 : Int)+1) * 187013269843126911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155160023291021349 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P03AtanRatio) = N3.frac (109451077849) 1099511627776 := root129_rdn_cert (109451077849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109451077849 : Int) * 1099511627776 = (109451077849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P03AtanRatio) = q11EdgeS002G020082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P03AtanUp_exact : rup q11EdgeS002G020082P03AtanRatio = q11EdgeS002G020082P03AtanUp := by
  have hBridge1 : q11EdgeS002G020082P03AtanRatio = N3.frac (18616268750000000) (187013269843126911) := rfl
  have hInt2 : 0 < (187013269843126911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109451077850 : Int)-1) * 187013269843126911 < (18616268750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31853246552105560 rfl
  have hInt4 : (18616268750000000 : Int) * 1099511627776 ≤ (109451077850 : Int) * 187013269843126911 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155160023291021350 rfl
  have hBridge5 : (rup q11EdgeS002G020082P03AtanRatio) = N3.frac (109451077850) 1099511627776 := root129_rup_cert (109451077850 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P03AtanUp = N3.frac (54725538925) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109451077850 : Int) * 549755813888 = (54725538925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P03AtanRatio) = q11EdgeS002G020082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P03AtanH0 : Rat := ((8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G020082P03AtanH1 : Rat := ((2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G020082P03AtanH2 : Rat := ((1215824751879369091299742973098273200949147518069814262386316545818657403093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G020082P03AtanH3 : Rat := ((143582560437852862092821495863900528897766753642335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G020082P03AtanH4 : Rat := ((13190368169780150195566727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G020082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P03AtanP1 : Rat := ((11979538442307858466801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G020082P03AtanP2 : Rat := ((143509341290731792039570297363665062419173601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G020082P03AtanP3 : Rat := ((1719175670822599966830968094318006157732057249493526390789314120401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G020082P03AtanP4 : Rat := ((20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G020082P03AtanP5 : Rat := ((246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G020082P03AtanP6 : Rat := ((2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G020082P03AtanH6_exact : hsum (-q11EdgeS002G020082P03AtanDown ^ 2) 6 0 = q11EdgeS002G020082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge8 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (-11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P03AtanH5_exact : hsum (-q11EdgeS002G020082P03AtanDown ^ 2) 5 1 = q11EdgeS002G020082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge8 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (-11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11979538442307858466801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH6)) = q11EdgeS002G020082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P03AtanDown ^ 2) 5 0 q11EdgeS002G020082P03AtanH6 q11EdgeS002G020082P03AtanH5 q11EdgeS002G020082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e121b775e7ea8cc0 : q11EdgeS002G020082P03AtanH4 = N3.frac (13190368169780150195566727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanH4_exact : hsum (-q11EdgeS002G020082P03AtanDown ^ 2) 4 2 = q11EdgeS002G020082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge8 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (-11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P03AtanH4 = N3.frac (13190368169780150195566727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e121b775e7ea8cc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11979538442307858466801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11979538442307858466801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH5) = N3.frac (-11979538442307858466801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11979538442307858466801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13190368169780150195566727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH5)) = N3.frac (13190368169780150195566727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13190368169780150195566727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13190368169780150195566727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH5)) = q11EdgeS002G020082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P03AtanDown ^ 2) 4 1 q11EdgeS002G020082P03AtanH5 q11EdgeS002G020082P03AtanH4 q11EdgeS002G020082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e86a046ac1968212 : q11EdgeS002G020082P03AtanH3 = N3.frac (143582560437852862092821495863900528897766753642335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanH3_exact : hsum (-q11EdgeS002G020082P03AtanDown ^ 2) 3 3 = q11EdgeS002G020082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge8 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (-11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P03AtanH3 = N3.frac (143582560437852862092821495863900528897766753642335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e86a046ac1968212
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P03AtanH4 = N3.frac (13190368169780150195566727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e121b775e7ea8cc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11979538442307858466801 : Int) * (13190368169780150195566727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-158014522558075258477614653573070006881509730327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH4) = N3.frac (-158014522558075258477614653573070006881509730327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-158014522558075258477614653573070006881509730327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143582560437852862092821495863900528897766753642335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH4)) = N3.frac (143582560437852862092821495863900528897766753642335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143582560437852862092821495863900528897766753642335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143582560437852862092821495863900528897766753642335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH4)) = q11EdgeS002G020082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P03AtanDown ^ 2) 3 2 q11EdgeS002G020082P03AtanH4 q11EdgeS002G020082P03AtanH3 q11EdgeS002G020082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_985e1b87ba351803 : q11EdgeS002G020082P03AtanH2 = N3.frac (1215824751879369091299742973098273200949147518069814262386316545818657403093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanH2_exact : hsum (-q11EdgeS002G020082P03AtanDown ^ 2) 2 4 = q11EdgeS002G020082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge8 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (-11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P03AtanH2 = N3.frac (1215824751879369091299742973098273200949147518069814262386316545818657403093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_985e1b87ba351803
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P03AtanH3 = N3.frac (143582560437852862092821495863900528897766753642335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e86a046ac1968212
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11979538442307858466801 : Int) * (143582560437852862092821495863900528897766753642335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1720052802410249820296438983313866103859764492997935118391310335425620335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH3) = N3.frac (-1720052802410249820296438983313866103859764492997935118391310335425620335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1720052802410249820296438983313866103859764492997935118391310335425620335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215824751879369091299742973098273200949147518069814262386316545818657403093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH3)) = N3.frac (1215824751879369091299742973098273200949147518069814262386316545818657403093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215824751879369091299742973098273200949147518069814262386316545818657403093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215824751879369091299742973098273200949147518069814262386316545818657403093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH3)) = q11EdgeS002G020082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P03AtanDown ^ 2) 2 3 q11EdgeS002G020082P03AtanH3 q11EdgeS002G020082P03AtanH2 q11EdgeS002G020082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec40c3bf21c38d00 : q11EdgeS002G020082P03AtanH1 = N3.frac (2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanH1_exact : hsum (-q11EdgeS002G020082P03AtanDown ^ 2) 1 5 = q11EdgeS002G020082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge8 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (-11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P03AtanH1 = N3.frac (2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec40c3bf21c38d00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P03AtanH2 = N3.frac (1215824751879369091299742973098273200949147518069814262386316545818657403093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_985e1b87ba351803
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11979538442307858466801 : Int) * (1215824751879369091299742973098273200949147518069814262386316545818657403093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14565019354248315719944167502700863114612111356191060728937701177112354856538073336602499215215493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH2) = N3.frac (-14565019354248315719944167502700863114612111356191060728937701177112354856538073336602499215215493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14565019354248315719944167502700863114612111356191060728937701177112354856538073336602499215215493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH2)) = N3.frac (2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH2)) = q11EdgeS002G020082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P03AtanDown ^ 2) 1 4 q11EdgeS002G020082P03AtanH2 q11EdgeS002G020082P03AtanH1 q11EdgeS002G020082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_94eb84c60002b644 : q11EdgeS002G020082P03AtanH0 = N3.frac (8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanH0_exact : hsum (-q11EdgeS002G020082P03AtanDown ^ 2) 0 6 = q11EdgeS002G020082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge8 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (-11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P03AtanH0 = N3.frac (8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94eb84c60002b644
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P03AtanH1 = N3.frac (2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec40c3bf21c38d00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11979538442307858466801 : Int) * (2452500007134402829446305903123131829251511611965742888559895355857551428420101761939918711196529787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29379818115226875848091429957969141639040986444623777008862810086399825599861926460022608721293146470272107426417547101387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH1) = N3.frac (-29379818115226875848091429957969141639040986444623777008862810086399825599861926460022608721293146470272107426417547101387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29379818115226875848091429957969141639040986444623777008862810086399825599861926460022608721293146470272107426417547101387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH1)) = N3.frac (8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P03AtanDown ^ 2)) * q11EdgeS002G020082P03AtanH1)) = q11EdgeS002G020082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P03AtanDown ^ 2) 0 5 q11EdgeS002G020082P03AtanH1 q11EdgeS002G020082P03AtanH0 q11EdgeS002G020082P03AtanH1_exact hBridge33
theorem q11EdgeS002G020082P03AtanP0_exact : (q11EdgeS002G020082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16dfc19d85d2b5ae : q11EdgeS002G020082P03AtanP1 = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanP1_exact : (q11EdgeS002G020082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P03AtanP1 = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16dfc19d85d2b5ae
  have hBridge2 : q11EdgeS002G020082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge10 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11979538442307858466801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P03AtanP0 * (q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11979538442307858466801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11979538442307858466801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P03AtanP0 * (q11EdgeS002G020082P03AtanDown ^ 2)) = q11EdgeS002G020082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03AtanDown ^ 2) 0 q11EdgeS002G020082P03AtanP0 q11EdgeS002G020082P03AtanP1 q11EdgeS002G020082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a28bfdcdb72382d : q11EdgeS002G020082P03AtanP2 = N3.frac (143509341290731792039570297363665062419173601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanP2_exact : (q11EdgeS002G020082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P03AtanP2 = N3.frac (143509341290731792039570297363665062419173601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a28bfdcdb72382d
  have hBridge2 : q11EdgeS002G020082P03AtanP1 = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16dfc19d85d2b5ae
  have hBridge3 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge10 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11979538442307858466801 : Int) * (11979538442307858466801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (143509341290731792039570297363665062419173601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P03AtanP1 * (q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (143509341290731792039570297363665062419173601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143509341290731792039570297363665062419173601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (143509341290731792039570297363665062419173601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P03AtanP1 * (q11EdgeS002G020082P03AtanDown ^ 2)) = q11EdgeS002G020082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03AtanDown ^ 2) 1 q11EdgeS002G020082P03AtanP1 q11EdgeS002G020082P03AtanP2 q11EdgeS002G020082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_542eec6aae4a67a7 : q11EdgeS002G020082P03AtanP3 = N3.frac (1719175670822599966830968094318006157732057249493526390789314120401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanP3_exact : (q11EdgeS002G020082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P03AtanP3 = N3.frac (1719175670822599966830968094318006157732057249493526390789314120401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_542eec6aae4a67a7
  have hBridge2 : q11EdgeS002G020082P03AtanP2 = N3.frac (143509341290731792039570297363665062419173601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a28bfdcdb72382d
  have hBridge3 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge10 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143509341290731792039570297363665062419173601 : Int) * (11979538442307858466801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1719175670822599966830968094318006157732057249493526390789314120401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P03AtanP2 * (q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (1719175670822599966830968094318006157732057249493526390789314120401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1719175670822599966830968094318006157732057249493526390789314120401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1719175670822599966830968094318006157732057249493526390789314120401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P03AtanP2 * (q11EdgeS002G020082P03AtanDown ^ 2)) = q11EdgeS002G020082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03AtanDown ^ 2) 2 q11EdgeS002G020082P03AtanP2 q11EdgeS002G020082P03AtanP3 q11EdgeS002G020082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_63157bddff078ee5 : q11EdgeS002G020082P03AtanP4 = N3.frac (20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanP4_exact : (q11EdgeS002G020082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P03AtanP4 = N3.frac (20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63157bddff078ee5
  have hBridge2 : q11EdgeS002G020082P03AtanP3 = N3.frac (1719175670822599966830968094318006157732057249493526390789314120401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_542eec6aae4a67a7
  have hBridge3 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge10 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1719175670822599966830968094318006157732057249493526390789314120401 : Int) * (11979538442307858466801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P03AtanP3 * (q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P03AtanP3 * (q11EdgeS002G020082P03AtanDown ^ 2)) = q11EdgeS002G020082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03AtanDown ^ 2) 3 q11EdgeS002G020082P03AtanP3 q11EdgeS002G020082P03AtanP4 q11EdgeS002G020082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95eac7128a07fbe0 : q11EdgeS002G020082P03AtanP5 = N3.frac (246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanP5_exact : (q11EdgeS002G020082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P03AtanP5 = N3.frac (246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95eac7128a07fbe0
  have hBridge2 : q11EdgeS002G020082P03AtanP4 = N3.frac (20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63157bddff078ee5
  have hBridge3 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge10 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20594931037699736851220533498207171831587185491499152544798737396600425368563031775307201 : Int) * (11979538442307858466801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P03AtanP4 * (q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P03AtanP4 * (q11EdgeS002G020082P03AtanDown ^ 2)) = q11EdgeS002G020082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03AtanDown ^ 2) 4 q11EdgeS002G020082P03AtanP4 q11EdgeS002G020082P03AtanP5 q11EdgeS002G020082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c2c07765242f5fbf : q11EdgeS002G020082P03AtanP6 = N3.frac (2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanP6_exact : (q11EdgeS002G020082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P03AtanP6 = N3.frac (2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2c07765242f5fbf
  have hBridge2 : q11EdgeS002G020082P03AtanP5 = N3.frac (246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95eac7128a07fbe0
  have hBridge3 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109451077849 : Int) * (109451077849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11979538442307858466801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P03AtanDown ^ 2) = (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanDown) := pow_two q11EdgeS002G020082P03AtanDown
  have hBridge10 : (q11EdgeS002G020082P03AtanDown ^ 2) = N3.frac (11979538442307858466801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246717768082803272755618984578339465924885559472333548028610322517070352578290886675950361045795162030634734001 : Int) * (11979538442307858466801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P03AtanP5 * (q11EdgeS002G020082P03AtanDown ^ 2)) = N3.frac (2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P03AtanP5 * (q11EdgeS002G020082P03AtanDown ^ 2)) = q11EdgeS002G020082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P03AtanDown ^ 2) 5 q11EdgeS002G020082P03AtanP5 q11EdgeS002G020082P03AtanP6 q11EdgeS002G020082P03AtanP5_exact hBridge19
def q11EdgeS002G020082P03AtanSeries : QI := ⟨((15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Rat) / (45045 * 2 ^ 520)), ((15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G020082P03AtanShifted : QI := ⟨((15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Rat) / (45045 * 2 ^ 520)), ((15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G020082P03AtanPositive : QI := ⟨((4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G020082P03AtanValue : QI := ⟨((101126071231 : Rat) / 68719476736), ((809008569849 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1e37a031a46e165a : q11EdgeS002G020082P03AtanSeries.lo = N3.frac (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_034b693a45547e44 : q11EdgeS002G020082P03AtanSeries.hi = N3.frac (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanSeries_exact : atser q11EdgeS002G020082P03AtanRatio = q11EdgeS002G020082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P03AtanRatio q11EdgeS002G020082P03AtanDown q11EdgeS002G020082P03AtanUp q11EdgeS002G020082P03AtanH0 q11EdgeS002G020082P03AtanP6 q11EdgeS002G020082P03AtanSeries
    q11EdgeS002G020082P03AtanDown_exact q11EdgeS002G020082P03AtanUp_exact q11EdgeS002G020082P03AtanH0_exact q11EdgeS002G020082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P03AtanDown = N3.frac (109451077849) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082P03AtanUp = N3.frac (54725538925) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G020082P03AtanH0 = N3.frac (8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_94eb84c60002b644
  have hBridge7 : q11EdgeS002G020082P03AtanP6 = N3.frac (2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2c07765242f5fbf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (109451077849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109451077849 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (109451077849 : Int) * (8918116009455911387309668501032467002913389585708635694949371860326944184688492812931698540394384439455132383459152517446453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (976097409617372177385676117776887682812397113349861743279483915598294322550618060682664330864505442445237921644588622098596057991919597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanH0) = N3.frac (976097409617372177385676117776887682812397113349861743279483915598294322550618060682664330864505442445237921644588622098596057991919597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (109451077849 : Int) * (2955564987148336598913885406025872667522931695603641425825528383105026959902916897487818076720931383474748471156078545444404324400801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (323489773496151273598579560422002763041213691008223728745911266150787402131577958829116728844332115500481967042197683906994182011424320528957049 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanP6) = N3.frac (323489773496151273598579560422002763041213691008223728745911266150787402131577958829116728844332115500481967042197683906994182011424320528957049) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (323489773496151273598579560422002763041213691008223728745911266150787402131577958829116728844332115500481967042197683906994182011424320528957049 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (323489773496151273598579560422002763041213691008223728745911266150787402131577958829116728844332115500481967042197683906994182011424320528957049 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanP6) / (13 : Rat)) = N3.frac (323489773496151273598579560422002763041213691008223728745911266150787402131577958829116728844332115500481967042197683906994182011424320528957049) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((976097409617372177385676117776887682812397113349861743279483915598294322550618060682664330864505442445237921644588622098596057991919597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (323489773496151273598579560422002763041213691008223728745911266150787402131577958829116728844332115500481967042197683906994182011424320528957049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanH0) - ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanP6) / (13 : Rat))) = N3.frac (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((976097409617372177385676117776887682812397113349861743279483915598294322550618060682664330864505442445237921644588622098596057991919597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (323489773496151273598579560422002763041213691008223728745911266150787402131577958829116728844332115500481967042197683906994182011424320528957049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15340381692291295951301959161365417377668875828524862468808459519165313304104218337095469259958163224409324715518280370963230103061539693520805379821953823478721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanH0) + ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanP6) / (13 : Rat))) = N3.frac (15340381692291295951301959161365417377668875828524862468808459519165313304104218337095469259958163224409324715518280370963230103061539693520805379821953823478721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54725538925 : Int) * 1099511627776 - (109451077849 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G020082P03AtanUp - q11EdgeS002G020082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15340381692291295951301959161365417377668875828524862468808459519165313304104218337095469259958163224409324715518280370963230103061539693520805379821953823478721 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanH0) + ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P03AtanUp - q11EdgeS002G020082P03AtanDown)) = N3.frac (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082P03AtanSeries.lo = N3.frac (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e37a031a46e165a
  have hBridge52 : q11EdgeS002G020082P03AtanSeries.hi = N3.frac (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_034b693a45547e44
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanH0) - ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanP6) / (13 : Rat))) = q11EdgeS002G020082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanH0) + ((q11EdgeS002G020082P03AtanDown * q11EdgeS002G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P03AtanUp - q11EdgeS002G020082P03AtanDown)) = q11EdgeS002G020082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_37fd28165da143d6 : q11EdgeS002G020082P03AtanShifted.lo = N3.frac (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fec218f4be7a1b1 : q11EdgeS002G020082P03AtanShifted.hi = N3.frac (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanShifted_exact : atanS q11EdgeS002G020082P03AtanReduced = q11EdgeS002G020082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P03AtanReduced q11EdgeS002G020082P03AtanRatio q11EdgeS002G020082P03AtanIndex q11EdgeS002G020082P03AtanSeries q11EdgeS002G020082P03AtanShifted
    q11EdgeS002G020082P03AtanIndex_exact q11EdgeS002G020082P03AtanRatio_exact q11EdgeS002G020082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P03AtanSeries.lo = N3.frac (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e37a031a46e165a
  have hBridge5 : q11EdgeS002G020082P03AtanSeries.hi = N3.frac (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_034b693a45547e44
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082P03AtanSeries.lo) = N3.frac (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082P03AtanSeries.hi) = N3.frac (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082P03AtanShifted.lo = N3.frac (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37fd28165da143d6
  have hBridge17 : q11EdgeS002G020082P03AtanShifted.hi = N3.frac (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fec218f4be7a1b1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082P03AtanSeries.lo) = q11EdgeS002G020082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082P03AtanSeries.hi) = q11EdgeS002G020082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5ef1f8e6964f76b5 : q11EdgeS002G020082P03AtanPositive.lo = N3.frac (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3f8974db037dd26 : q11EdgeS002G020082P03AtanPositive.hi = N3.frac (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P03AtanPositive_exact : atanP q11EdgeS002G020082P03AtanMagnitude = q11EdgeS002G020082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P03AtanMagnitude q11EdgeS002G020082P03AtanReduced q11EdgeS002G020082P03AtanShifted q11EdgeS002G020082P03AtanPositive
    q11EdgeS002G020082P03AtanReduced_exact q11EdgeS002G020082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P03AtanMagnitude = N3.frac (187013269843126911) (18616268750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18616268750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18616268749999999 rfl
  have hInt7 : (1 : Int) * 18616268750000000 < (187013269843126911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168397001093126910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P03AtanShifted.lo = N3.frac (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37fd28165da143d6
  have hBridge24 : q11EdgeS002G020082P03AtanShifted.hi = N3.frac (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fec218f4be7a1b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15340381692431915114750943031428001424884909004767308072144803144655764029350543207070605602316482412821819711359174775075593864389865147585278920633575664456641 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P03AtanShifted.hi) = N3.frac (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15340381692289054167171630833039379221315151349376986857929772528725104139029793380398697424703477445478433493957862030931627673112064223839466209280688151129151 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P03AtanShifted.lo) = N3.frac (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P03AtanPositive.lo = N3.frac (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ef1f8e6964f76b5
  have hBridge46 : q11EdgeS002G020082P03AtanPositive.hi = N3.frac (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3f8974db037dd26
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P03AtanShifted.hi) = q11EdgeS002G020082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P03AtanShifted.lo) = q11EdgeS002G020082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P03AtanValue_exact : atanI q11EdgeS002G020082P03AtanArgument = q11EdgeS002G020082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P03AtanArgument q11EdgeS002G020082P03AtanMagnitude q11EdgeS002G020082P03AtanPositive q11EdgeS002G020082P03AtanValue
    q11EdgeS002G020082P03AtanMagnitude_exact q11EdgeS002G020082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P03AtanArgument = N3.frac (187013269843126911) (18616268750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18616268750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18616268749999999 rfl
  have hInt7 : (0 : Int) * 18616268750000000 ≤ (187013269843126911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187013269843126911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P03AtanPositive.lo = N3.frac (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ef1f8e6964f76b5
  have hBridge10 : q11EdgeS002G020082P03AtanPositive.hi = N3.frac (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3f8974db037dd26
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1618017139696 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 436910526397633544846678081746014675524860614035303619626152611629366112358811502322976806786545963120363185923529179015606594322196773638480975270299449280112748749737951232 rfl
  have hInt13 : (4339680035213280204270981073148686964013051231732321360616542611409662208963646583438617902752630012167036374733277765048359131506141190894140501545503726429850529326067874307 : Int) * 1099511627776 < ((1618017139696 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2512087072256000665848204516125969400707112205244893449219344581888440824822159804171361219389861092056870627806989688956597232099991376963262695234969389119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P03AtanPositive.lo) = N3.frac (1618017139696) 1099511627776 := root129_rdn_cert (1618017139696 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1618017139698 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 483924163334782438918616283577331230761321171712745948895594700212853361688313886511098402833004850343088705088535164308586293919788122985624106622064780985878453218101428223 rfl
  have hInt17 : (4339680035216005060616203054672011558321869227931488127887485011362894933548916203246232041534241903141329853983905297916102565880843149776882775090320804140552156919316874749 : Int) * 1099511627776 ≤ (1618017139698 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2465073435318851771776266314294652845470651647567451119949902493304953575492657419983239623343402204834145108641983703663617532502400027616119563883204057414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G020082P03AtanPositive.hi) = N3.frac (1618017139698) 1099511627776 := root129_rup_cert (1618017139698 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P03AtanValue.lo = N3.frac (101126071231) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G020082P03AtanValue.hi = N3.frac (809008569849) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1618017139696 : Int) * 68719476736 = (101126071231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P03AtanPositive.lo) = q11EdgeS002G020082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1618017139698 : Int) * 549755813888 = (809008569849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P03AtanPositive.hi) = q11EdgeS002G020082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P03 : EV := ⟨⟨((-67904142501 : Rat) / 137438953472), ((-271616570001 : Rat) / 549755813888)⟩, ⟨((1261761997571 : Rat) / 2199023255552), ((1261761997577 : Rat) / 2199023255552)⟩, ⟨((101126071231 : Rat) / 68719476736), ((809008569849 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G020082P03AtU_exact : edge q11EdgeS002G020082P03U q11EdgeS002G020082Y = q11EdgeS002G020082P03 := by
  refine q11Edge082_exact q11EdgeS002G020082P03U q11EdgeS002G020082Y q11EdgeS002G020082P03LogArgument q11EdgeS002G020082P03AtanArgument q11EdgeS002G020082P03LogValue q11EdgeS002G020082P03AtanValue q11EdgeS002G020082P03
    q11EdgeS002G020082P03LogArgument_exact q11EdgeS002G020082P03AtanArgument_exact q11EdgeS002G020082P03LogValue_exact q11EdgeS002G020082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P03U = N3.frac (555242398164243798759) (314364166454793861250) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (314364166454793861250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314364166454793861249 rfl
  have hInt18 : (0 : Int) * 314364166454793861250 ≤ (555242398164243798759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555242398164243798759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P03LogValue.lo = N3.frac (1261761997571) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082P03LogValue.hi = N3.frac (1261761997577) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1261761997571 : Int) * (2199023255552 : Int) = (1261761997571 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.lo) = N3.frac (1261761997571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1261761997577 : Int) * (2199023255552 : Int) = (1261761997577 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.hi) = N3.frac (1261761997577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P03AtanValue.lo = N3.frac (101126071231) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G020082P03AtanValue.hi = N3.frac (809008569849) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1261761997571 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-937261257981 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.lo) - (1 : Rat)) = N3.frac (-937261257981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314364166454793861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691294112746311627003039580160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (555242398164243798759 : Int) * (-937261257981 : Int) * (691294112746311627003039580160000 : Int) = (-520407188587806427878438546645579 : Int) * 314364166454793861250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.lo) - (1 : Rat))) = N3.frac (-520407188587806427878438546645579) (691294112746311627003039580160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270036762791527979298062336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (101126071231 : Int) * (270036762791527979298062336 : Int) = (69867625816176398431015625 : Int) * 251491333163835089 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P03AtanValue.lo) = N3.frac (69867625816176398431015625) (270036762791527979298062336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691294112746311627003039580160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270036762791527979298062336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (53176470211254740538695352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-520407188587806427878438546645579 : Int) * 270036762791527979298062336 + (69867625816176398431015625 : Int) * 691294112746311627003039580160000) * (53176470211254740538695352320000 : Int) = (-26272774346030372915002965126583 : Int) * 691294112746311627003039580160000 * 270036762791527979298062336 := rfl
  have hBridge57 : ((q11EdgeS002G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P03AtanValue.lo)) = N3.frac (-26272774346030372915002965126583) (53176470211254740538695352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1261761997577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-937261257975 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.hi) - (1 : Rat)) = N3.frac (-937261257975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314364166454793861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27651764509852465080121583206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (555242398164243798759 : Int) * (-937261257975 : Int) * (27651764509852465080121583206400 : Int) = (-20816287543378998939578123354121 : Int) * 314364166454793861250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.hi) - (1 : Rat))) = N3.frac (-20816287543378998939578123354121) (27651764509852465080121583206400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (809008569849 : Int) * (2160294102332223834384498688 : Int) = (558941006530102083722109375 : Int) * 251491333163835089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P03AtanValue.hi) = N3.frac (558941006530102083722109375) (2160294102332223834384498688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27651764509852465080121583206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27651764509852465080121583206400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20816287543378998939578123354121 : Int) * 2160294102332223834384498688 + (558941006530102083722109375 : Int) * 27651764509852465080121583206400) * (27651764509852465080121583206400 : Int) = (-13661842659793692267935123354121 : Int) * 27651764509852465080121583206400 * 2160294102332223834384498688 := rfl
  have hBridge77 : ((q11EdgeS002G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P03AtanValue.hi)) = N3.frac (-13661842659793692267935123354121) (27651764509852465080121583206400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (53176470211254740538695352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-543233140008 : Int) * 53176470211254740538695352320000 ≤ (-26272774346030372915002965126583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6398596699593390313611399790592 rfl
  have hInt80 : (-26272774346030372915002965126583 : Int) * 1099511627776 < ((-543233140008 : Int)+1) * 53176470211254740538695352320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46777873511661350225083952529407 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P03AtanValue.lo))) = N3.frac (-543233140008) 1099511627776 := root129_rdn_cert (-543233140008 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27651764509852465080121583206400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-543233140002 : Int)-1) * 27651764509852465080121583206400 < (-13661842659793692267935123354121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21310861889784012771371257954303 rfl
  have hInt84 : (-13661842659793692267935123354121 : Int) * 1099511627776 ≤ (-543233140002 : Int) * 27651764509852465080121583206400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6340902620068452308750325252096 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P03AtanValue.hi))) = N3.frac (-543233140002) 1099511627776 := root129_rup_cert (-543233140002 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P03.g.lo = N3.frac (-67904142501) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-543233140008 : Int) * 137438953472 = (-67904142501 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P03AtanValue.lo))) = q11EdgeS002G020082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P03.g.hi = N3.frac (-271616570001) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-543233140002 : Int) * 549755813888 = (-271616570001 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P03AtanValue.hi))) = q11EdgeS002G020082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P03.l.lo = N3.frac (1261761997571) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1261761997571 : Int) * 2199023255552 = (1261761997571 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.lo) = q11EdgeS002G020082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P03.l.hi = N3.frac (1261761997577) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1261761997577 : Int) * 2199023255552 = (1261761997577 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P03LogValue.hi) = q11EdgeS002G020082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P03.a.lo = N3.frac (101126071231) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101126071231 : Int) * 68719476736 = (101126071231 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G020082P03AtanValue.lo = q11EdgeS002G020082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P03.a.hi = N3.frac (809008569849) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (809008569849 : Int) * 549755813888 = (809008569849 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G020082P03AtanValue.hi = q11EdgeS002G020082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P03_exact : edge (q11EdgeS002G020082X - pinnedEdge 3) q11EdgeS002G020082Y = q11EdgeS002G020082P03 := by
  rw [q11EdgeS002G020082P03U_exact]
  exact q11EdgeS002G020082P03AtU_exact

end Li2Lean.P0.Q11Data
end
