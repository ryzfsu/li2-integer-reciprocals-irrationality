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
def q11EdgeS002G020082E0U : Rat := ((3006880008793959848161 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082E0LogArgument : Rat := ((9090206763812686492716050171067838175081921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082E0AtanArgument : Rat := ((3006880008793959848161 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082E0U_exact : q11EdgeS002G020082X = q11EdgeS002G020082E0U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082E0U = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006880008793959848161 : Int) * 1257456665819175445000 = (3006880008793959848161 : Int) * 1257456665819175445000 := rfl
  have hBridge6 : q11EdgeS002G020082X = q11EdgeS002G020082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G020082E0LogArgument_exact : q11EdgeS002G020082E0U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082E0LogArgument := by
  have hBridge1 : q11EdgeS002G020082E0U = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3006880008793959848161 : Int) * (3006880008793959848161 : Int) * (1581197266413077471910230259690948025000000 : Int) = (9041327387284764053810425171067838175081921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082E0U * q11EdgeS002G020082E0U) = N3.frac (9041327387284764053810425171067838175081921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0U ^ 2) = (q11EdgeS002G020082E0U * q11EdgeS002G020082E0U) := pow_two q11EdgeS002G020082E0U
  have hBridge8 : (q11EdgeS002G020082E0U ^ 2) = N3.frac (9041327387284764053810425171067838175081921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9041327387284764053810425171067838175081921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (9090206763812686492716050171067838175081921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082E0U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (9090206763812686492716050171067838175081921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082E0LogArgument = N3.frac (9090206763812686492716050171067838175081921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9090206763812686492716050171067838175081921 : Int) * 1581197266413077471910230259690948025000000 = (9090206763812686492716050171067838175081921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082E0U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082E0AtanArgument_exact : q11EdgeS002G020082E0U / q11EdgeS002G020082Y = q11EdgeS002G020082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G020082E0U = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3006880008793959848161 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (3006880008793959848161 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082E0U / q11EdgeS002G020082Y) = N3.frac (3006880008793959848161) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082E0AtanArgument = N3.frac (3006880008793959848161) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3006880008793959848161 : Int) * 221086807675000000000 = (3006880008793959848161 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082E0U / q11EdgeS002G020082Y) = q11EdgeS002G020082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082E0LogK : Int := 3
def q11EdgeS002G020082E0LogDown : Rat := ((197532042807 : Rat) / 274877906944)
def q11EdgeS002G020082E0LogUp : Rat := ((790128171229 : Rat) / 1099511627776)
def q11EdgeS002G020082E0LogY : Rat := ((-77345864137 : Rat) / 472409949751)
theorem q11EdgeS002G020082E0LogK_exact : logRed q11EdgeS002G020082E0LogArgument = q11EdgeS002G020082E0LogK := by
  have hBridge1 : q11EdgeS002G020082E0LogArgument = N3.frac (9090206763812686492716050171067838175081921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-315192640976414638269746621208723657323519 : Int) * 9090206763812686492716050171067838175081921 + (1812023292582193264097496283345805144463737 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082E0LogArgument.num = (9090206763812686492716050171067838175081921 : Int) ∧ q11EdgeS002G020082E0LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (-315192640976414638269746621208723657323519) (1812023292582193264097496283345805144463737) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9090206763812686492716050171067838175081921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9090206763812686492716050171067838175081921 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9090206763812686492716050171067838175081921 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9090206763812686492716050171067838175081921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (9090206763812686492716050171067838175081921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082E0LogArgument / pow2z (2 : Int)) = N3.frac (9090206763812686492716050171067838175081921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6324789065652309887640921038763792100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6324789065652309887640921038763792099999999 rfl
  have hInt41 : (4 : Int) * 6324789065652309887640921038763792100000000 < (9090206763812686492716050171067838175081921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971464028828819927584466358148346125245762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G020082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G020082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9090206763812686492716050171067838175081921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G020082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G020082E0LogDown_exact : rdn (q11EdgeS002G020082E0LogArgument / pow2z q11EdgeS002G020082E0LogK) = q11EdgeS002G020082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G020082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogArgument = N3.frac (9090206763812686492716050171067838175081921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12649578131304619775281842077527584200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9090206763812686492716050171067838175081921 : Int) * 1 * (12649578131304619775281842077527584200000000 : Int) = (9090206763812686492716050171067838175081921 : Int) * 1581197266413077471910230259690948025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E0LogArgument / pow2z q11EdgeS002G020082E0LogK) = N3.frac (9090206763812686492716050171067838175081921) (12649578131304619775281842077527584200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12649578131304619775281842077527584200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790128171228 : Int) * 12649578131304619775281842077527584200000000 ≤ (9090206763812686492716050171067838175081921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6671216734466491960111712334888843259037696 rfl
  have hInt18 : (9090206763812686492716050171067838175081921 : Int) * 1099511627776 < ((790128171228 : Int)+1) * 12649578131304619775281842077527584200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5978361396838127815170129742638740940962303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082E0LogArgument / pow2z q11EdgeS002G020082E0LogK)) = N3.frac (790128171228) 1099511627776 := root129_rdn_cert (790128171228 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082E0LogDown = N3.frac (197532042807) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790128171228 : Int) * 274877906944 = (197532042807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082E0LogArgument / pow2z q11EdgeS002G020082E0LogK)) = q11EdgeS002G020082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082E0LogUp_exact : rup (q11EdgeS002G020082E0LogArgument / pow2z q11EdgeS002G020082E0LogK) = q11EdgeS002G020082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G020082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogArgument = N3.frac (9090206763812686492716050171067838175081921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12649578131304619775281842077527584200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9090206763812686492716050171067838175081921 : Int) * 1 * (12649578131304619775281842077527584200000000 : Int) = (9090206763812686492716050171067838175081921 : Int) * 1581197266413077471910230259690948025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E0LogArgument / pow2z q11EdgeS002G020082E0LogK) = N3.frac (9090206763812686492716050171067838175081921) (12649578131304619775281842077527584200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12649578131304619775281842077527584200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790128171229 : Int)-1) * 12649578131304619775281842077527584200000000 < (9090206763812686492716050171067838175081921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6671216734466491960111712334888843259037695 rfl
  have hInt18 : (9090206763812686492716050171067838175081921 : Int) * 1099511627776 ≤ (790128171229 : Int) * 12649578131304619775281842077527584200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5978361396838127815170129742638740940962304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082E0LogArgument / pow2z q11EdgeS002G020082E0LogK)) = N3.frac (790128171229) 1099511627776 := root129_rup_cert (790128171229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082E0LogUp = N3.frac (790128171229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790128171229 : Int) * 1099511627776 = (790128171229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082E0LogArgument / pow2z q11EdgeS002G020082E0LogK)) = q11EdgeS002G020082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082E0LogY_exact : logCoordinate q11EdgeS002G020082E0LogDown = q11EdgeS002G020082E0LogY := by
  have hBridge1 : q11EdgeS002G020082E0LogDown = N3.frac (197532042807) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((197532042807 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-77345864137 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082E0LogDown - (1 : Rat)) = N3.frac (-77345864137) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((197532042807 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (472409949751 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082E0LogDown + (1 : Rat)) = N3.frac (472409949751) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-77345864137 : Int) * 274877906944 * (472409949751 : Int) = (-77345864137 : Int) * 274877906944 * (472409949751 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082E0LogDown - (1 : Rat)) / (q11EdgeS002G020082E0LogDown + (1 : Rat))) = N3.frac (-77345864137) (472409949751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082E0LogDown = ((q11EdgeS002G020082E0LogDown - (1 : Rat)) / (q11EdgeS002G020082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082E0LogDown = N3.frac (-77345864137) (472409949751) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt23 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-77345864137 : Int) * 472409949751 = (-77345864137 : Int) * 472409949751 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082E0LogDown = q11EdgeS002G020082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082E0LogH0 : Rat := ((1935619701831182335053413525541084926580892837753884050269689950124731099203958846264299606715756345637657904747891211308 : Rat) / 1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465)
def q11EdgeS002G020082E0LogH1 : Rat := ((2912045734540048092219626983903319899062831720882241336901677279749914426121113434388005403837347 : Rat) / 8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465)
def q11EdgeS002G020082E0LogH2 : Rat := ((7853409295928405927638355863769477886783351919431212138472981078014755168 : Rat) / 38513896149908770134439492337276469369653171088972167325222263306259993465)
def q11EdgeS002G020082E0LogH3 : Rat := ((5035788364703966914266660468580708130484352831055 : Rat) / 34515119285364706565092605299143987006430809332693)
def q11EdgeS002G020082E0LogH4 : Rat := ((2508724211153059159374932 : Rat) / 22093944901750492151238099)
def q11EdgeS002G020082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082E0LogP1 : Rat := ((5982382699099262754769 : Rat) / 223171160623742344962001)
def q11EdgeS002G020082E0LogP2 : Rat := ((35788902758482180174580143777546330632243361 : Rat) / 49805366934148205721634351081015854266133924001)
def q11EdgeS002G020082E0LogP3 : Rat := ((214102912682089675254175856009051495464593757110095504467271338609 : Rat) / 11115121543985215046014283502821491881573786750064117554176699366886001)
def q11EdgeS002G020082E0LogP4 : Rat := ((1280845560656093405324000955985286959605689793237438269996909028027156424561927528576321 : Rat) / 2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001)
def q11EdgeS002G020082E0LogP5 : Rat := ((7662508322287108535722665922984075631579279583267971100393213502331045487703035677090504311993400591123224849 : Rat) / 553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001)
def q11EdgeS002G020082E0LogP6 : Rat := ((45840057218954515899353106951608326174575461565935843013279969684308953327570404062507234088766110499451891302167531757446734054881 : Rat) / 123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001)
theorem q11EdgeS002G020082E0LogH6_exact : hsum (q11EdgeS002G020082E0LogY ^ 2) 6 0 = q11EdgeS002G020082E0LogH6 := by
  have hBridge1 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt2 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge6 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge8 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082E0LogH5_exact : hsum (q11EdgeS002G020082E0LogY ^ 2) 5 1 = q11EdgeS002G020082E0LogH5 := by
  have hBridge1 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt2 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge6 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge8 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5982382699099262754769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 223171160623742344962001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH6)) = q11EdgeS002G020082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 5 0 q11EdgeS002G020082E0LogH6 q11EdgeS002G020082E0LogH5 q11EdgeS002G020082E0LogH6_exact hBridge32
theorem q11EdgeS002G020082E0LogH4_exact : hsum (q11EdgeS002G020082E0LogY ^ 2) 4 2 = q11EdgeS002G020082E0LogH4 := by
  have hBridge1 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt2 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge6 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge8 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogH4 = N3.frac (2508724211153059159374932) (22093944901750492151238099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2454882766861165794582011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5982382699099262754769 : Int) * (1 : Int) * (2454882766861165794582011 : Int) = (5982382699099262754769 : Int) * 223171160623742344962001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH5) = N3.frac (5982382699099262754769) (2454882766861165794582011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2454882766861165794582011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22093944901750492151238099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2454882766861165794582011 + (5982382699099262754769 : Int) * 9) * (22093944901750492151238099 : Int) = (2508724211153059159374932 : Int) * 9 * 2454882766861165794582011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH5)) = N3.frac (2508724211153059159374932) (22093944901750492151238099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22093944901750492151238099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22093944901750492151238099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2508724211153059159374932 : Int) * 22093944901750492151238099 = (2508724211153059159374932 : Int) * 22093944901750492151238099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH5)) = q11EdgeS002G020082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 4 1 q11EdgeS002G020082E0LogH5 q11EdgeS002G020082E0LogH4 q11EdgeS002G020082E0LogH5_exact hBridge32
theorem q11EdgeS002G020082E0LogH3_exact : hsum (q11EdgeS002G020082E0LogY ^ 2) 3 3 = q11EdgeS002G020082E0LogH3 := by
  have hBridge1 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt2 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge6 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge8 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogH3 = N3.frac (5035788364703966914266660468580708130484352831055) (34515119285364706565092605299143987006430809332693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E0LogH4 = N3.frac (2508724211153059159374932) (22093944901750492151238099) := rfl
  have hInt19 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22093944901750492151238099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4930731326480672366441800757020569572347258476099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5982382699099262754769 : Int) * (2508724211153059159374932 : Int) * (4930731326480672366441800757020569572347258476099 : Int) = (15008148317613506832122815937162651162442050708 : Int) * 223171160623742344962001 * 22093944901750492151238099 := rfl
  have hBridge23 : ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH4) = N3.frac (15008148317613506832122815937162651162442050708) (4930731326480672366441800757020569572347258476099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4930731326480672366441800757020569572347258476099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34515119285364706565092605299143987006430809332693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4930731326480672366441800757020569572347258476099 + (15008148317613506832122815937162651162442050708 : Int) * 7) * (34515119285364706565092605299143987006430809332693 : Int) = (5035788364703966914266660468580708130484352831055 : Int) * 7 * 4930731326480672366441800757020569572347258476099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH4)) = N3.frac (5035788364703966914266660468580708130484352831055) (34515119285364706565092605299143987006430809332693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34515119285364706565092605299143987006430809332693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34515119285364706565092605299143987006430809332693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5035788364703966914266660468580708130484352831055 : Int) * 34515119285364706565092605299143987006430809332693 = (5035788364703966914266660468580708130484352831055 : Int) * 34515119285364706565092605299143987006430809332693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH4)) = q11EdgeS002G020082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 3 2 q11EdgeS002G020082E0LogH4 q11EdgeS002G020082E0LogH3 q11EdgeS002G020082E0LogH4_exact hBridge32
theorem q11EdgeS002G020082E0LogH2_exact : hsum (q11EdgeS002G020082E0LogY ^ 2) 2 4 = q11EdgeS002G020082E0LogH2 := by
  have hBridge1 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt2 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge6 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge8 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogH2 = N3.frac (7853409295928405927638355863769477886783351919431212138472981078014755168) (38513896149908770134439492337276469369653171088972167325222263306259993465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E0LogH3 = N3.frac (5035788364703966914266660468580708130484352831055) (34515119285364706565092605299143987006430809332693) := rfl
  have hInt19 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34515119285364706565092605299143987006430809332693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7702779229981754026887898467455293873930634217794433465044452661251998693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5982382699099262754769 : Int) * (5035788364703966914266660468580708130484352831055 : Int) * (7702779229981754026887898467455293873930634217794433465044452661251998693 : Int) = (30126013189330380150091479262836802570543540327355734685705683352551295 : Int) * 223171160623742344962001 * 34515119285364706565092605299143987006430809332693 := rfl
  have hBridge23 : ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH3) = N3.frac (30126013189330380150091479262836802570543540327355734685705683352551295) (7702779229981754026887898467455293873930634217794433465044452661251998693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7702779229981754026887898467455293873930634217794433465044452661251998693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38513896149908770134439492337276469369653171088972167325222263306259993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7702779229981754026887898467455293873930634217794433465044452661251998693 + (30126013189330380150091479262836802570543540327355734685705683352551295 : Int) * 5) * (38513896149908770134439492337276469369653171088972167325222263306259993465 : Int) = (7853409295928405927638355863769477886783351919431212138472981078014755168 : Int) * 5 * 7702779229981754026887898467455293873930634217794433465044452661251998693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH3)) = N3.frac (7853409295928405927638355863769477886783351919431212138472981078014755168) (38513896149908770134439492337276469369653171088972167325222263306259993465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38513896149908770134439492337276469369653171088972167325222263306259993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38513896149908770134439492337276469369653171088972167325222263306259993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7853409295928405927638355863769477886783351919431212138472981078014755168 : Int) * 38513896149908770134439492337276469369653171088972167325222263306259993465 = (7853409295928405927638355863769477886783351919431212138472981078014755168 : Int) * 38513896149908770134439492337276469369653171088972167325222263306259993465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH3)) = q11EdgeS002G020082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 2 3 q11EdgeS002G020082E0LogH3 q11EdgeS002G020082E0LogH2 q11EdgeS002G020082E0LogH3_exact hBridge32
theorem q11EdgeS002G020082E0LogH1_exact : hsum (q11EdgeS002G020082E0LogY ^ 2) 1 5 = q11EdgeS002G020082E0LogH1 := by
  have hBridge1 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt2 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge6 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge8 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogH1 = N3.frac (2912045734540048092219626983903319899062831720882241336901677279749914426121113434388005403837347) (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E0LogH2 = N3.frac (7853409295928405927638355863769477886783351919431212138472981078014755168) (38513896149908770134439492337276469369653171088972167325222263306259993465) := rfl
  have hInt19 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38513896149908770134439492337276469369653171088972167325222263306259993465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5982382699099262754769 : Int) * (7853409295928405927638355863769477886783351919431212138472981078014755168 : Int) * (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 : Int) = (46982099900907417805195072355995977511579508139456669625609880136535500174643394331604759396192 : Int) * 223171160623742344962001 * 38513896149908770134439492337276469369653171088972167325222263306259993465 := rfl
  have hBridge23 : ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH2) = N3.frac (46982099900907417805195072355995977511579508139456669625609880136535500174643394331604759396192) (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 + (46982099900907417805195072355995977511579508139456669625609880136535500174643394331604759396192 : Int) * 3) * (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 : Int) = (2912045734540048092219626983903319899062831720882241336901677279749914426121113434388005403837347 : Int) * 3 * 8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH2)) = N3.frac (2912045734540048092219626983903319899062831720882241336901677279749914426121113434388005403837347) (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2912045734540048092219626983903319899062831720882241336901677279749914426121113434388005403837347 : Int) * 8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 = (2912045734540048092219626983903319899062831720882241336901677279749914426121113434388005403837347 : Int) * 8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH2)) = q11EdgeS002G020082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 1 4 q11EdgeS002G020082E0LogH2 q11EdgeS002G020082E0LogH1 q11EdgeS002G020082E0LogH2_exact hBridge32
theorem q11EdgeS002G020082E0LogH0_exact : hsum (q11EdgeS002G020082E0LogY ^ 2) 0 6 = q11EdgeS002G020082E0LogH0 := by
  have hBridge1 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt2 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge6 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge8 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082E0LogH0 = N3.frac (1935619701831182335053413525541084926580892837753884050269689950124731099203958846264299606715756345637657904747891211308) (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082E0LogH1 = N3.frac (2912045734540048092219626983903319899062831720882241336901677279749914426121113434388005403837347) (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465) := rfl
  have hInt19 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5982382699099262754769 : Int) * (2912045734540048092219626983903319899062831720882241336901677279749914426121113434388005403837347 : Int) * (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 : Int) = (17420972021298188111146414243524235583007761154499949288255872600609217011642057453828070631765940854855706386824557843 : Int) * 223171160623742344962001 * 8595190903917422023243295734641971764653756638228354001828202198840136777839410120169201933323465 := rfl
  have hBridge23 : ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH1) = N3.frac (17420972021298188111146414243524235583007761154499949288255872600609217011642057453828070631765940854855706386824557843) (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 + (17420972021298188111146414243524235583007761154499949288255872600609217011642057453828070631765940854855706386824557843 : Int) * 1) * (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 : Int) = (1935619701831182335053413525541084926580892837753884050269689950124731099203958846264299606715756345637657904747891211308 : Int) * 1 * 1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH1)) = N3.frac (1935619701831182335053413525541084926580892837753884050269689950124731099203958846264299606715756345637657904747891211308) (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1935619701831182335053413525541084926580892837753884050269689950124731099203958846264299606715756345637657904747891211308 : Int) * 1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 = (1935619701831182335053413525541084926580892837753884050269689950124731099203958846264299606715756345637657904747891211308 : Int) * 1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082E0LogY ^ 2) * q11EdgeS002G020082E0LogH1)) = q11EdgeS002G020082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 0 5 q11EdgeS002G020082E0LogH1 q11EdgeS002G020082E0LogH0 q11EdgeS002G020082E0LogH1_exact hBridge32
theorem q11EdgeS002G020082E0LogP0_exact : (q11EdgeS002G020082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082E0LogP0 := by
  have hBridge1 : q11EdgeS002G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082E0LogP1_exact : (q11EdgeS002G020082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082E0LogP1 := by
  have hBridge1 : q11EdgeS002G020082E0LogP1 = N3.frac (5982382699099262754769) (223171160623742344962001) := rfl
  have hBridge2 : q11EdgeS002G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt4 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge8 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge10 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5982382699099262754769 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 1 * 223171160623742344962001 := rfl
  have hBridge15 : (q11EdgeS002G020082E0LogP0 * (q11EdgeS002G020082E0LogY ^ 2)) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5982382699099262754769 : Int) * 223171160623742344962001 = (5982382699099262754769 : Int) * 223171160623742344962001 := rfl
  have hBridge19 : (q11EdgeS002G020082E0LogP0 * (q11EdgeS002G020082E0LogY ^ 2)) = q11EdgeS002G020082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 0 q11EdgeS002G020082E0LogP0 q11EdgeS002G020082E0LogP1 q11EdgeS002G020082E0LogP0_exact hBridge19
theorem q11EdgeS002G020082E0LogP2_exact : (q11EdgeS002G020082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082E0LogP2 := by
  have hBridge1 : q11EdgeS002G020082E0LogP2 = N3.frac (35788902758482180174580143777546330632243361) (49805366934148205721634351081015854266133924001) := rfl
  have hBridge2 : q11EdgeS002G020082E0LogP1 = N3.frac (5982382699099262754769) (223171160623742344962001) := rfl
  have hBridge3 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt4 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge8 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge10 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge9.trans hBridge8
  have hInt11 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49805366934148205721634351081015854266133924001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5982382699099262754769 : Int) * (5982382699099262754769 : Int) * (49805366934148205721634351081015854266133924001 : Int) = (35788902758482180174580143777546330632243361 : Int) * 223171160623742344962001 * 223171160623742344962001 := rfl
  have hBridge15 : (q11EdgeS002G020082E0LogP1 * (q11EdgeS002G020082E0LogY ^ 2)) = N3.frac (35788902758482180174580143777546330632243361) (49805366934148205721634351081015854266133924001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49805366934148205721634351081015854266133924001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49805366934148205721634351081015854266133924001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35788902758482180174580143777546330632243361 : Int) * 49805366934148205721634351081015854266133924001 = (35788902758482180174580143777546330632243361 : Int) * 49805366934148205721634351081015854266133924001 := rfl
  have hBridge19 : (q11EdgeS002G020082E0LogP1 * (q11EdgeS002G020082E0LogY ^ 2)) = q11EdgeS002G020082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 1 q11EdgeS002G020082E0LogP1 q11EdgeS002G020082E0LogP2 q11EdgeS002G020082E0LogP1_exact hBridge19
theorem q11EdgeS002G020082E0LogP3_exact : (q11EdgeS002G020082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082E0LogP3 := by
  have hBridge1 : q11EdgeS002G020082E0LogP3 = N3.frac (214102912682089675254175856009051495464593757110095504467271338609) (11115121543985215046014283502821491881573786750064117554176699366886001) := rfl
  have hBridge2 : q11EdgeS002G020082E0LogP2 = N3.frac (35788902758482180174580143777546330632243361) (49805366934148205721634351081015854266133924001) := rfl
  have hBridge3 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt4 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge8 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge10 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge9.trans hBridge8
  have hInt11 : (49805366934148205721634351081015854266133924001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11115121543985215046014283502821491881573786750064117554176699366886001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35788902758482180174580143777546330632243361 : Int) * (5982382699099262754769 : Int) * (11115121543985215046014283502821491881573786750064117554176699366886001 : Int) = (214102912682089675254175856009051495464593757110095504467271338609 : Int) * 49805366934148205721634351081015854266133924001 * 223171160623742344962001 := rfl
  have hBridge15 : (q11EdgeS002G020082E0LogP2 * (q11EdgeS002G020082E0LogY ^ 2)) = N3.frac (214102912682089675254175856009051495464593757110095504467271338609) (11115121543985215046014283502821491881573786750064117554176699366886001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11115121543985215046014283502821491881573786750064117554176699366886001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11115121543985215046014283502821491881573786750064117554176699366886001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214102912682089675254175856009051495464593757110095504467271338609 : Int) * 11115121543985215046014283502821491881573786750064117554176699366886001 = (214102912682089675254175856009051495464593757110095504467271338609 : Int) * 11115121543985215046014283502821491881573786750064117554176699366886001 := rfl
  have hBridge19 : (q11EdgeS002G020082E0LogP2 * (q11EdgeS002G020082E0LogY ^ 2)) = q11EdgeS002G020082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 2 q11EdgeS002G020082E0LogP2 q11EdgeS002G020082E0LogP3 q11EdgeS002G020082E0LogP2_exact hBridge19
theorem q11EdgeS002G020082E0LogP4_exact : (q11EdgeS002G020082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082E0LogP4 := by
  have hBridge1 : q11EdgeS002G020082E0LogP4 = N3.frac (1280845560656093405324000955985286959605689793237438269996909028027156424561927528576321) (2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001) := rfl
  have hBridge2 : q11EdgeS002G020082E0LogP3 = N3.frac (214102912682089675254175856009051495464593757110095504467271338609) (11115121543985215046014283502821491881573786750064117554176699366886001) := rfl
  have hBridge3 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt4 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge8 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge10 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge9.trans hBridge8
  have hInt11 : (11115121543985215046014283502821491881573786750064117554176699366886001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214102912682089675254175856009051495464593757110095504467271338609 : Int) * (5982382699099262754769 : Int) * (2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001 : Int) = (1280845560656093405324000955985286959605689793237438269996909028027156424561927528576321 : Int) * 11115121543985215046014283502821491881573786750064117554176699366886001 * 223171160623742344962001 := rfl
  have hBridge15 : (q11EdgeS002G020082E0LogP3 * (q11EdgeS002G020082E0LogY ^ 2)) = N3.frac (1280845560656093405324000955985286959605689793237438269996909028027156424561927528576321) (2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1280845560656093405324000955985286959605689793237438269996909028027156424561927528576321 : Int) * 2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001 = (1280845560656093405324000955985286959605689793237438269996909028027156424561927528576321 : Int) * 2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001 := rfl
  have hBridge19 : (q11EdgeS002G020082E0LogP3 * (q11EdgeS002G020082E0LogY ^ 2)) = q11EdgeS002G020082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 3 q11EdgeS002G020082E0LogP3 q11EdgeS002G020082E0LogP4 q11EdgeS002G020082E0LogP3_exact hBridge19
theorem q11EdgeS002G020082E0LogP5_exact : (q11EdgeS002G020082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082E0LogP5 := by
  have hBridge1 : q11EdgeS002G020082E0LogP5 = N3.frac (7662508322287108535722665922984075631579279583267971100393213502331045487703035677090504311993400591123224849) (553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001) := rfl
  have hBridge2 : q11EdgeS002G020082E0LogP4 = N3.frac (1280845560656093405324000955985286959605689793237438269996909028027156424561927528576321) (2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001) := rfl
  have hBridge3 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt4 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge8 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge10 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge9.trans hBridge8
  have hInt11 : (2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1280845560656093405324000955985286959605689793237438269996909028027156424561927528576321 : Int) * (5982382699099262754769 : Int) * (553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001 : Int) = (7662508322287108535722665922984075631579279583267971100393213502331045487703035677090504311993400591123224849 : Int) * 2480574575445143441051456200473873525152599318392021356948976103561367035451489212170043848001 * 223171160623742344962001 := rfl
  have hBridge15 : (q11EdgeS002G020082E0LogP4 * (q11EdgeS002G020082E0LogY ^ 2)) = N3.frac (7662508322287108535722665922984075631579279583267971100393213502331045487703035677090504311993400591123224849) (553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7662508322287108535722665922984075631579279583267971100393213502331045487703035677090504311993400591123224849 : Int) * 553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001 = (7662508322287108535722665922984075631579279583267971100393213502331045487703035677090504311993400591123224849 : Int) * 553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001 := rfl
  have hBridge19 : (q11EdgeS002G020082E0LogP4 * (q11EdgeS002G020082E0LogY ^ 2)) = q11EdgeS002G020082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 4 q11EdgeS002G020082E0LogP4 q11EdgeS002G020082E0LogP5 q11EdgeS002G020082E0LogP4_exact hBridge19
theorem q11EdgeS002G020082E0LogP6_exact : (q11EdgeS002G020082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082E0LogP6 := by
  have hBridge1 : q11EdgeS002G020082E0LogP6 = N3.frac (45840057218954515899353106951608326174575461565935843013279969684308953327570404062507234088766110499451891302167531757446734054881) (123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001) := rfl
  have hBridge2 : q11EdgeS002G020082E0LogP5 = N3.frac (7662508322287108535722665922984075631579279583267971100393213502331045487703035677090504311993400591123224849) (553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001) := rfl
  have hBridge3 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hInt4 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge8 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge10 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge9.trans hBridge8
  have hInt11 : (553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7662508322287108535722665922984075631579279583267971100393213502331045487703035677090504311993400591123224849 : Int) * (5982382699099262754769 : Int) * (123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001 : Int) = (45840057218954515899353106951608326174575461565935843013279969684308953327570404062507234088766110499451891302167531757446734054881 : Int) * 553592707015839580647118935439411454833444466551048802592044466817928393129095754346456431770271401091717806164810001 * 223171160623742344962001 := rfl
  have hBridge15 : (q11EdgeS002G020082E0LogP5 * (q11EdgeS002G020082E0LogY ^ 2)) = N3.frac (45840057218954515899353106951608326174575461565935843013279969684308953327570404062507234088766110499451891302167531757446734054881) (123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45840057218954515899353106951608326174575461565935843013279969684308953327570404062507234088766110499451891302167531757446734054881 : Int) * 123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001 = (45840057218954515899353106951608326174575461565935843013279969684308953327570404062507234088766110499451891302167531757446734054881 : Int) * 123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001 := rfl
  have hBridge19 : (q11EdgeS002G020082E0LogP5 * (q11EdgeS002G020082E0LogY ^ 2)) = q11EdgeS002G020082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0LogY ^ 2) 5 q11EdgeS002G020082E0LogP5 q11EdgeS002G020082E0LogP6 q11EdgeS002G020082E0LogP5_exact hBridge19
def q11EdgeS002G020082E0LogPositive : QI := ⟨((1923062693015 : Rat) / 1099511627776), ((480765673323 : Rat) / 274877906944)⟩
theorem q11EdgeS002G020082E0LogPositive_exact : logPos q11EdgeS002G020082E0LogArgument q11EdgeS002G020082E0LogK = q11EdgeS002G020082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082E0LogArgument q11EdgeS002G020082E0LogK q11EdgeS002G020082E0LogDown q11EdgeS002G020082E0LogUp q11EdgeS002G020082E0LogY q11EdgeS002G020082E0LogH0 q11EdgeS002G020082E0LogP6 q11EdgeS002G020082E0LogPositive
    q11EdgeS002G020082E0LogDown_exact q11EdgeS002G020082E0LogUp_exact q11EdgeS002G020082E0LogY_exact q11EdgeS002G020082E0LogH0_exact q11EdgeS002G020082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E0LogDown = N3.frac (197532042807) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G020082E0LogUp = N3.frac (790128171229) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082E0LogY = N3.frac (-77345864137) (472409949751) := rfl
  have hBridge7 : q11EdgeS002G020082E0LogH0 = N3.frac (1935619701831182335053413525541084926580892837753884050269689950124731099203958846264299606715756345637657904747891211308) (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465) := rfl
  have hBridge8 : q11EdgeS002G020082E0LogP6 = N3.frac (45840057218954515899353106951608326174575461565935843013279969684308953327570404062507234088766110499451891302167531757446734054881) (123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (197532042807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197532042806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (472409949751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472409949750 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-77345864137 : Int) * 1 < (0 : Int) * 472409949751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77345864136 rfl
  have hBridge16 : q11EdgeS002G020082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G020082E0LogY) = N3.frac (77345864137) (472409949751) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-77345864137) (472409949751))
  have hInt18 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-77345864137 : Int) * (1935619701831182335053413525541084926580892837753884050269689950124731099203958846264299606715756345637657904747891211308 : Int) * (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 : Int) = (-149712178478735078997115735184578934142904357369068299996210717091461757802688069775697787374499423086885900931514480867084926061196 : Int) * 472409949751 * 1918198729809884146942267111297560690997885076599384100981434077524121882192316788810471536083990404782802198361066653465 := rfl
  have hBridge22 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0) = N3.frac (-149712178478735078997115735184578934142904357369068299996210717091461757802688069775697787374499423086885900931514480867084926061196) (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-149712178478735078997115735184578934142904357369068299996210717091461757802688069775697787374499423086885900931514480867084926061196 : Int) * (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 : Int) = (-299424356957470157994231470369157868285808714738136599992421434182923515605376139551395574748998846173771801863028961734169852122392 : Int) * 1 * 906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) = N3.frac (-299424356957470157994231470369157868285808714738136599992421434182923515605376139551395574748998846173771801863028961734169852122392) (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58364325136515454489977588984126813007733032486923908918702310644214704194954751876021482277532865493016293291296019122011745722321672389707307096721751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77345864137 : Int) * (45840057218954515899353106951608326174575461565935843013279969684308953327570404062507234088766110499451891302167531757446734054881 : Int) * (58364325136515454489977588984126813007733032486923908918702310644214704194954751876021482277532865493016293291296019122011745722321672389707307096721751 : Int) = (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697 : Int) * 472409949751 * 123545926937564270814852846382734258152339642225690800612686756485069178919150575526383336302722489719774516247000880628181021586735729772001 := rfl
  have hBridge32 : ((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) = N3.frac (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697) (58364325136515454489977588984126813007733032486923908918702310644214704194954751876021482277532865493016293291296019122011745722321672389707307096721751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (472409949751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-77345864137 : Int) * (-77345864137 : Int) * (223171160623742344962001 : Int) = (5982382699099262754769 : Int) * 472409949751 * 472409949751 := rfl
  have hBridge37 : (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) = N3.frac (5982382699099262754769) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G020082E0LogY ^ 2) = (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogY) := pow_two q11EdgeS002G020082E0LogY
  have hBridge39 : (q11EdgeS002G020082E0LogY ^ 2) = N3.frac (5982382699099262754769) (223171160623742344962001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 223171160623742344962001 - (5982382699099262754769 : Int) * 1) * (223171160623742344962001 : Int) = (217188777924643082207232 : Int) * 1 * 223171160623742344962001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2)) = N3.frac (217188777924643082207232) (223171160623742344962001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (58364325136515454489977588984126813007733032486923908918702310644214704194954751876021482277532865493016293291296019122011745722321672389707307096721751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (223171160623742344962001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (56799796243241649079238852255374612412386204356722896996157720370641627915839654155023777530365718117430090421643861933562638776225420262360224714719232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (217188777924643082207232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697 : Int) * 223171160623742344962001 * (56799796243241649079238852255374612412386204356722896996157720370641627915839654155023777530365718117430090421643861933562638776225420262360224714719232 : Int) = (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697 : Int) * 58364325136515454489977588984126813007733032486923908918702310644214704194954751876021482277532865493016293291296019122011745722321672389707307096721751 * (217188777924643082207232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))) = N3.frac (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697) (56799796243241649079238852255374612412386204356722896996157720370641627915839654155023777530365718117430090421643861933562638776225420262360224714719232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (56799796243241649079238852255374612412386204356722896996157720370641627915839654155023777530365718117430090421643861933562638776225420262360224714719232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697 : Int) * (28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616 : Int) = (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697 : Int) * 1 * 56799796243241649079238852255374612412386204356722896996157720370641627915839654155023777530365718117430090421643861933562638776225420262360224714719232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2)))) = N3.frac (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697) (28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G020082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G020082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G020082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G020082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((790128171229 : Int) * 274877906944 - (197532042807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G020082E0LogUp - q11EdgeS002G020082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790128171228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (197532042807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (790128171228 : Int) = (1 : Int) * 1099511627776 * (197532042807 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G020082E0LogUp - q11EdgeS002G020082E0LogDown) / q11EdgeS002G020082E0LogDown) = N3.frac (1) (790128171228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-299424356957470157994231470369157868285808714738136599992421434182923515605376139551395574748998846173771801863028961734169852122392 : Int) * 28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616 - (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697 : Int) * 906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215) * (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) = (-985327427167206501197367109824168804679318275988797078269418909446377889429486956364949776338888355007726657191513423693543968322414171622106387820473169 : Int) * 906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 * 28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) = N3.frac (-985327427167206501197367109824168804679318275988797078269418909446377889429486956364949776338888355007726657191513423693543968322414171622106387820473169) (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G020082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-985327427167206501197367109824168804679318275988797078269418909446377889429486956364949776338888355007726657191513423693543968322414171622106387820473169 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680) * (284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 : Int) = (497393131814766817885725273551923135548655997888625571906409657270109398832700758370113955652997532030388185421441386083034349880897178554831584630752295219245163855743 : Int) * 2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) + ((q11EdgeS002G020082E0LogK : Rat) * L2.lo)) = N3.frac (497393131814766817885725273551923135548655997888625571906409657270109398832700758370113955652997532030388185421441386083034349880897178554831584630752295219245163855743) (284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-299424356957470157994231470369157868285808714738136599992421434182923515605376139551395574748998846173771801863028961734169852122392 : Int) * 28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616 + (3545538837689562047933971776467927829936694593932938980963713221946039084806934528920877383409358580660535197625141924924107930223196927702697 : Int) * 906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215) * (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) = (-985327426422643345282559079758034731621053431702091213543501723443998112820818748555493525265504104491761355252801032192264164088351506275235033002906799 : Int) * 906176165561919395640127906346100570443183727083587829102187582347089456856871915920228537424053690439009736596723832318162380037215 * 28399898121620824539619426127687306206193102178361448498078860185320813957919827077511888765182859058715045210821930966781319388112710131180112357359616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) = N3.frac (-985327426422643345282559079758034731621053431702091213543501723443998112820818748555493525265504104491761355252801032192264164088351506275235033002906799) (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790128171228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-985327426422643345282559079758034731621053431702091213543501723443998112820818748555493525265504104491761355252801032192264164088351506275235033002906799 : Int) * 790128171228 + (1 : Int) * 2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680) * (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) = (-985327426418869287589949988589780249833888871404219292734829336356155656861315178967142817065030656430590715074198700360692282196908795691887288335832239 : Int) * 2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 * 790128171228 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) + ((q11EdgeS002G020082E0LogUp - q11EdgeS002G020082E0LogDown) / q11EdgeS002G020082E0LogDown)) = N3.frac (-985327426418869287589949988589780249833888871404219292734829336356155656861315178967142817065030656430590715074198700360692282196908795691887288335832239) (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G020082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-985327426418869287589949988589780249833888871404219292734829336356155656861315178967142817065030656430590715074198700360692282196908795691887288335832239 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680) * (284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 : Int) = (497393131886133815949419568399668946493729080222648025881089642342856256365685169452971375207765373761130848526294760939634818074610775297915082163777696686694517588097 : Int) * 2981989302770186576660039743407167151650275728727952092298280319458685465581581843138748320344200201165079747136302751512038535751834563773911797522759680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) + ((q11EdgeS002G020082E0LogUp - q11EdgeS002G020082E0LogDown) / q11EdgeS002G020082E0LogDown)) + ((q11EdgeS002G020082E0LogK : Rat) * L2.hi)) = N3.frac (497393131886133815949419568399668946493729080222648025881089642342856256365685169452971375207765373761130848526294760939634818074610775297915082163777696686694517588097) (284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1923062693015 : Int) * 284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 ≤ (497393131814766817885725273551923135548655997888625571906409657270109398832700758370113955652997532030388185421441386083034349880897178554831584630752295219245163855743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264174684981480392492383881022508259800240465230277279372119933109206531345263491545681420612981965547491798893073347612421707496387193300299244440352913043826375917568 rfl
  have hInt115 : (497393131814766817885725273551923135548655997888625571906409657270109398832700758370113955652997532030388185421441386083034349880897178554831584630752295219245163855743 : Int) * 1099511627776 < ((1923062693015 : Int)+1) * 284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20209976003530381801519445336970419060450197986118298277786255804013441797511266138906851514570086107808317372824665646706723418666609549843405927647086956173624082431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) + ((q11EdgeS002G020082E0LogK : Rat) * L2.lo))) = N3.frac (1923062693015) 1099511627776 := root129_rdn_cert (1923062693015 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1923062693292 : Int)-1) * 284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 < (497393131886133815949419568399668946493729080222648025881089642342856256365685169452971375207765373761130848526294760939634818074610775297915082163777696686694517588097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242852463617660943464552482308854578612315132939529324021290894740951384884726554581081156555822320471172063893113049446726020272926048680967228303490914143593952182271 rfl
  have hInt119 : (497393131886133815949419568399668946493729080222648025881089642342856256365685169452971375207765373761130848526294760939634818074610775297915082163777696686694517588097 : Int) * 1099511627776 ≤ (1923062693292 : Int) * 284384660985010774293903326359478678860690663216395577649906188913219973142774757684588272127552051655300116265898013259128430915053802850142650368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41532197367349830829350844050624100248375530276866253628615294172268588258048203103507115571729731184128052372784963812402410642127754169175422064509085856406047817728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) + ((q11EdgeS002G020082E0LogUp - q11EdgeS002G020082E0LogDown) / q11EdgeS002G020082E0LogDown)) + ((q11EdgeS002G020082E0LogK : Rat) * L2.hi))) = N3.frac (1923062693292) 1099511627776 := root129_rup_cert (1923062693292 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G020082E0LogPositive.lo = N3.frac (1923062693015) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G020082E0LogPositive.hi = N3.frac (480765673323) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1923062693015 : Int) * 1099511627776 = (1923062693015 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) + ((q11EdgeS002G020082E0LogK : Rat) * L2.lo))) = q11EdgeS002G020082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1923062693292 : Int) * 274877906944 = (480765673323 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G020082E0LogY * q11EdgeS002G020082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G020082E0LogY) * q11EdgeS002G020082E0LogP6) / ((1 : Rat) - (q11EdgeS002G020082E0LogY ^ 2))))) + ((q11EdgeS002G020082E0LogUp - q11EdgeS002G020082E0LogDown) / q11EdgeS002G020082E0LogDown)) + ((q11EdgeS002G020082E0LogK : Rat) * L2.hi))) = q11EdgeS002G020082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G020082E0LogValue : QI := ⟨((1923062693015 : Rat) / 1099511627776), ((480765673323 : Rat) / 274877906944)⟩
theorem q11EdgeS002G020082E0LogValue_exact : logI q11EdgeS002G020082E0LogArgument = q11EdgeS002G020082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082E0LogArgument q11EdgeS002G020082E0LogK q11EdgeS002G020082E0LogPositive q11EdgeS002G020082E0LogValue q11EdgeS002G020082E0LogK_exact q11EdgeS002G020082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E0LogArgument = N3.frac (9090206763812686492716050171067838175081921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (9090206763812686492716050171067838175081921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9090206763812686492716050171067838175081920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082E0LogPositive.lo = N3.frac (1923062693015) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082E0LogPositive.hi = N3.frac (480765673323) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G020082E0LogValue.lo = N3.frac (1923062693015) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082E0LogValue.hi = N3.frac (480765673323) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1923062693015 : Int) * 1099511627776 = (1923062693015 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082E0LogPositive.lo = q11EdgeS002G020082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480765673323 : Int) * 274877906944 = (480765673323 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G020082E0LogPositive.hi = q11EdgeS002G020082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082E0AtanMagnitude : Rat := ((3006880008793959848161 : Rat) / 221086807675000000000)
def q11EdgeS002G020082E0AtanReduced : Rat := ((221086807675000000000 : Rat) / 3006880008793959848161)
def q11EdgeS002G020082E0AtanRatio : Rat := ((221086807675000000000 : Rat) / 3006880008793959848161)
def q11EdgeS002G020082E0AtanDown : Rat := ((80843769979 : Rat) / 1099511627776)
def q11EdgeS002G020082E0AtanUp : Rat := ((20210942495 : Rat) / 274877906944)
def q11EdgeS002G020082E0AtanIndex : Nat := 0
theorem q11EdgeS002G020082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082E0AtanArgument = q11EdgeS002G020082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082E0AtanArgument = N3.frac (3006880008793959848161) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (3006880008793959848161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006880008793959848161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082E0AtanMagnitude = N3.frac (3006880008793959848161) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006880008793959848161 : Int) * 221086807675000000000 = (3006880008793959848161 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082E0AtanArgument = q11EdgeS002G020082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082E0AtanMagnitude = q11EdgeS002G020082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G020082E0AtanMagnitude = N3.frac (3006880008793959848161) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (3006880008793959848161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2785793201118959848160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (3006880008793959848161 : Int) = (221086807675000000000 : Int) * 1 * (3006880008793959848161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082E0AtanMagnitude) = N3.frac (221086807675000000000) (3006880008793959848161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082E0AtanReduced = N3.frac (221086807675000000000) (3006880008793959848161) := rfl
  have hInt14 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 3006880008793959848161 = (221086807675000000000 : Int) * 3006880008793959848161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082E0AtanMagnitude) = q11EdgeS002G020082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082E0AtanIndex_exact : atIdx q11EdgeS002G020082E0AtanReduced = q11EdgeS002G020082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G020082E0AtanReduced = N3.frac (221086807675000000000) (3006880008793959848161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3006880008793959848161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3006880008793959848160 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 3006880008793959848161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238185547393959848160 rfl
  have hBridge13 : q11EdgeS002G020082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082E0AtanIndex]
theorem q11EdgeS002G020082E0AtanRatio_exact : (q11EdgeS002G020082E0AtanReduced - (q11EdgeS002G020082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082E0AtanReduced * ((q11EdgeS002G020082E0AtanIndex : Rat) / 4)) = q11EdgeS002G020082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G020082E0AtanReduced = N3.frac (221086807675000000000) (3006880008793959848161) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 3006880008793959848161) * (3006880008793959848161 : Int) = (221086807675000000000 : Int) * 3006880008793959848161 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082E0AtanReduced - ((q11EdgeS002G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (3006880008793959848161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3006880008793959848161 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082E0AtanReduced * ((q11EdgeS002G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082E0AtanReduced * ((q11EdgeS002G020082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (3006880008793959848161 : Int) = (221086807675000000000 : Int) * 3006880008793959848161 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082E0AtanReduced - ((q11EdgeS002G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082E0AtanReduced * ((q11EdgeS002G020082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (3006880008793959848161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082E0AtanRatio = N3.frac (221086807675000000000) (3006880008793959848161) := rfl
  have hInt35 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3006880008793959848161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 3006880008793959848161 = (221086807675000000000 : Int) * 3006880008793959848161 := rfl
  have hBridge38 : ((q11EdgeS002G020082E0AtanReduced - ((q11EdgeS002G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082E0AtanReduced * ((q11EdgeS002G020082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082E0AtanDown_exact : rdn q11EdgeS002G020082E0AtanRatio = q11EdgeS002G020082E0AtanDown := by
  have hBridge1 : q11EdgeS002G020082E0AtanRatio = N3.frac (221086807675000000000) (3006880008793959848161) := rfl
  have hInt2 : 0 < (3006880008793959848161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80843769979 : Int) * 3006880008793959848161 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1146312811510349841381 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((80843769979 : Int)+1) * 3006880008793959848161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1860567197283610006779 rfl
  have hBridge5 : (rdn q11EdgeS002G020082E0AtanRatio) = N3.frac (80843769979) 1099511627776 := root129_rdn_cert (80843769979 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80843769979 : Int) * 1099511627776 = (80843769979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082E0AtanRatio) = q11EdgeS002G020082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082E0AtanUp_exact : rup q11EdgeS002G020082E0AtanRatio = q11EdgeS002G020082E0AtanUp := by
  have hBridge1 : q11EdgeS002G020082E0AtanRatio = N3.frac (221086807675000000000) (3006880008793959848161) := rfl
  have hInt2 : 0 < (3006880008793959848161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80843769980 : Int)-1) * 3006880008793959848161 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1146312811510349841380 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (80843769980 : Int) * 3006880008793959848161 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1860567197283610006780 rfl
  have hBridge5 : (rup q11EdgeS002G020082E0AtanRatio) = N3.frac (80843769980) 1099511627776 := root129_rup_cert (80843769980 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082E0AtanUp = N3.frac (20210942495) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80843769980 : Int) * 274877906944 = (20210942495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082E0AtanRatio) = q11EdgeS002G020082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082E0AtanH0 : Rat := ((1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G020082E0AtanH1 : Rat := ((351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G020082E0AtanH2 : Rat := ((174245227133471000412295842175829738630641865884954352844929456763870881899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G020082E0AtanH3 : Rat := ((144082961178168261798430713949979417294047899628495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G020082E0AtanH4 : Rat := ((13239362579461163766823967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G020082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082E0AtanP1 : Rat := ((6535715144417461660441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G020082E0AtanP2 : Rat := ((42715572448967761728541533074946156784314481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G020082E0AtanP3 : Rat := ((279176813757179881298246429298578684578541238238051704342181146121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G020082E0AtanP4 : Rat := ((1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G020082E0AtanP5 : Rat := ((11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G020082E0AtanP6 : Rat := ((77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G020082E0AtanH6_exact : hsum (-q11EdgeS002G020082E0AtanDown ^ 2) 6 0 = q11EdgeS002G020082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge8 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (-6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082E0AtanH5_exact : hsum (-q11EdgeS002G020082E0AtanDown ^ 2) 5 1 = q11EdgeS002G020082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge8 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (-6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6535715144417461660441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH6)) = q11EdgeS002G020082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E0AtanDown ^ 2) 5 0 q11EdgeS002G020082E0AtanH6 q11EdgeS002G020082E0AtanH5 q11EdgeS002G020082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_606caeb5d8d0490e : q11EdgeS002G020082E0AtanH4 = N3.frac (13239362579461163766823967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanH4_exact : hsum (-q11EdgeS002G020082E0AtanDown ^ 2) 4 2 = q11EdgeS002G020082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge8 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (-6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E0AtanH4 = N3.frac (13239362579461163766823967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_606caeb5d8d0490e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6535715144417461660441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6535715144417461660441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH5) = N3.frac (-6535715144417461660441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6535715144417461660441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239362579461163766823967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH5)) = N3.frac (13239362579461163766823967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239362579461163766823967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239362579461163766823967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH5)) = q11EdgeS002G020082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E0AtanDown ^ 2) 4 1 q11EdgeS002G020082E0AtanH5 q11EdgeS002G020082E0AtanH4 q11EdgeS002G020082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_108411d8dc2b1a7d : q11EdgeS002G020082E0AtanH3 = N3.frac (144082961178168261798430713949979417294047899628495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanH3_exact : hsum (-q11EdgeS002G020082E0AtanDown ^ 2) 3 3 = q11EdgeS002G020082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge8 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (-6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E0AtanH3 = N3.frac (144082961178168261798430713949979417294047899628495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_108411d8dc2b1a7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E0AtanH4 = N3.frac (13239362579461163766823967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_606caeb5d8d0490e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6535715144417461660441 : Int) * (13239362579461163766823967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-86528702513018157676297784133228807412774589447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH4) = N3.frac (-86528702513018157676297784133228807412774589447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-86528702513018157676297784133228807412774589447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144082961178168261798430713949979417294047899628495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH4)) = N3.frac (144082961178168261798430713949979417294047899628495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144082961178168261798430713949979417294047899628495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144082961178168261798430713949979417294047899628495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH4)) = q11EdgeS002G020082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E0AtanDown ^ 2) 3 2 q11EdgeS002G020082E0AtanH4 q11EdgeS002G020082E0AtanH3 q11EdgeS002G020082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c8b132d393c436b2 : q11EdgeS002G020082E0AtanH2 = N3.frac (174245227133471000412295842175829738630641865884954352844929456763870881899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanH2_exact : hsum (-q11EdgeS002G020082E0AtanDown ^ 2) 2 4 = q11EdgeS002G020082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge8 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (-6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E0AtanH2 = N3.frac (174245227133471000412295842175829738630641865884954352844929456763870881899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c8b132d393c436b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E0AtanH3 = N3.frac (144082961178168261798430713949979417294047899628495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_108411d8dc2b1a7d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6535715144417461660441 : Int) * (144082961178168261798430713949979417294047899628495 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-134526455917809643290122079543838887255807981146384801821911432819695185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH3) = N3.frac (-134526455917809643290122079543838887255807981146384801821911432819695185) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-134526455917809643290122079543838887255807981146384801821911432819695185 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174245227133471000412295842175829738630641865884954352844929456763870881899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH3)) = N3.frac (174245227133471000412295842175829738630641865884954352844929456763870881899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174245227133471000412295842175829738630641865884954352844929456763870881899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174245227133471000412295842175829738630641865884954352844929456763870881899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH3)) = q11EdgeS002G020082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E0AtanDown ^ 2) 2 3 q11EdgeS002G020082E0AtanH3 q11EdgeS002G020082E0AtanH2 q11EdgeS002G020082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d88f6f6b14aadf3 : q11EdgeS002G020082E0AtanH1 = N3.frac (351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanH1_exact : hsum (-q11EdgeS002G020082E0AtanDown ^ 2) 1 5 = q11EdgeS002G020082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge8 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (-6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E0AtanH1 = N3.frac (351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d88f6f6b14aadf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E0AtanH2 = N3.frac (174245227133471000412295842175829738630641865884954352844929456763870881899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c8b132d393c436b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6535715144417461660441 : Int) * (174245227133471000412295842175829738630641865884954352844929456763870881899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1138817169818686828522530170076642751401490226270367920571268410201458998096087435272087551257459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH2) = N3.frac (-1138817169818686828522530170076642751401490226270367920571268410201458998096087435272087551257459) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1138817169818686828522530170076642751401490226270367920571268410201458998096087435272087551257459 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH2)) = N3.frac (351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH2)) = q11EdgeS002G020082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E0AtanDown ^ 2) 1 4 q11EdgeS002G020082E0AtanH2 q11EdgeS002G020082E0AtanH1 q11EdgeS002G020082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0ad48facdd246eb3 : q11EdgeS002G020082E0AtanH0 = N3.frac (1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanH0_exact : hsum (-q11EdgeS002G020082E0AtanDown ^ 2) 0 6 = q11EdgeS002G020082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge8 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (-6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082E0AtanH0 = N3.frac (1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ad48facdd246eb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082E0AtanH1 = N3.frac (351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d88f6f6b14aadf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6535715144417461660441 : Int) * (351299043757131476766656051347899456158044755962577339120690596880464795755709603318516656793277581 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2295990480502856732821105730459862737300331832099659258906451349017255966851792387307086429827632170883424445450879873221 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH1) = N3.frac (-2295990480502856732821105730459862737300331832099659258906451349017255966851792387307086429827632170883424445450879873221) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2295990480502856732821105730459862737300331832099659258906451349017255966851792387307086429827632170883424445450879873221 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH1)) = N3.frac (1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082E0AtanDown ^ 2)) * q11EdgeS002G020082E0AtanH1)) = q11EdgeS002G020082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082E0AtanDown ^ 2) 0 5 q11EdgeS002G020082E0AtanH1 q11EdgeS002G020082E0AtanH0 q11EdgeS002G020082E0AtanH1_exact hBridge33
theorem q11EdgeS002G020082E0AtanP0_exact : (q11EdgeS002G020082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_168a840ac551be89 : q11EdgeS002G020082E0AtanP1 = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanP1_exact : (q11EdgeS002G020082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G020082E0AtanP1 = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_168a840ac551be89
  have hBridge2 : q11EdgeS002G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge10 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6535715144417461660441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E0AtanP0 * (q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6535715144417461660441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6535715144417461660441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E0AtanP0 * (q11EdgeS002G020082E0AtanDown ^ 2)) = q11EdgeS002G020082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0AtanDown ^ 2) 0 q11EdgeS002G020082E0AtanP0 q11EdgeS002G020082E0AtanP1 q11EdgeS002G020082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4fca438585abd4ad : q11EdgeS002G020082E0AtanP2 = N3.frac (42715572448967761728541533074946156784314481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanP2_exact : (q11EdgeS002G020082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G020082E0AtanP2 = N3.frac (42715572448967761728541533074946156784314481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4fca438585abd4ad
  have hBridge2 : q11EdgeS002G020082E0AtanP1 = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_168a840ac551be89
  have hBridge3 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge10 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6535715144417461660441 : Int) * (6535715144417461660441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42715572448967761728541533074946156784314481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E0AtanP1 * (q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (42715572448967761728541533074946156784314481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42715572448967761728541533074946156784314481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42715572448967761728541533074946156784314481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E0AtanP1 * (q11EdgeS002G020082E0AtanDown ^ 2)) = q11EdgeS002G020082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0AtanDown ^ 2) 1 q11EdgeS002G020082E0AtanP1 q11EdgeS002G020082E0AtanP2 q11EdgeS002G020082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09d01752b8256147 : q11EdgeS002G020082E0AtanP3 = N3.frac (279176813757179881298246429298578684578541238238051704342181146121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanP3_exact : (q11EdgeS002G020082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G020082E0AtanP3 = N3.frac (279176813757179881298246429298578684578541238238051704342181146121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09d01752b8256147
  have hBridge2 : q11EdgeS002G020082E0AtanP2 = N3.frac (42715572448967761728541533074946156784314481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4fca438585abd4ad
  have hBridge3 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge10 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42715572448967761728541533074946156784314481 : Int) * (6535715144417461660441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (279176813757179881298246429298578684578541238238051704342181146121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E0AtanP2 * (q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (279176813757179881298246429298578684578541238238051704342181146121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279176813757179881298246429298578684578541238238051704342181146121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (279176813757179881298246429298578684578541238238051704342181146121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E0AtanP2 * (q11EdgeS002G020082E0AtanDown ^ 2)) = q11EdgeS002G020082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0AtanDown ^ 2) 2 q11EdgeS002G020082E0AtanP2 q11EdgeS002G020082E0AtanP3 q11EdgeS002G020082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a9772e24a147238 : q11EdgeS002G020082E0AtanP4 = N3.frac (1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanP4_exact : (q11EdgeS002G020082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G020082E0AtanP4 = N3.frac (1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a9772e24a147238
  have hBridge2 : q11EdgeS002G020082E0AtanP3 = N3.frac (279176813757179881298246429298578684578541238238051704342181146121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09d01752b8256147
  have hBridge3 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge10 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279176813757179881298246429298578684578541238238051704342181146121 : Int) * (6535715144417461660441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E0AtanP3 * (q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E0AtanP3 * (q11EdgeS002G020082E0AtanDown ^ 2)) = q11EdgeS002G020082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0AtanDown ^ 2) 3 q11EdgeS002G020082E0AtanP3 q11EdgeS002G020082E0AtanP4 q11EdgeS002G020082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_efe1278470dbced7 : q11EdgeS002G020082E0AtanP5 = N3.frac (11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanP5_exact : (q11EdgeS002G020082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G020082E0AtanP5 = N3.frac (11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efe1278470dbced7
  have hBridge2 : q11EdgeS002G020082E0AtanP4 = N3.frac (1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a9772e24a147238
  have hBridge3 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge10 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1824620129643013705160771693642931243592155196806393826716653100417793507319277106299361 : Int) * (6535715144417461660441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E0AtanP4 * (q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E0AtanP4 * (q11EdgeS002G020082E0AtanDown ^ 2)) = q11EdgeS002G020082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0AtanDown ^ 2) 4 q11EdgeS002G020082E0AtanP4 q11EdgeS002G020082E0AtanP5 q11EdgeS002G020082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8eeec2183ad0354f : q11EdgeS002G020082E0AtanP6 = N3.frac (77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanP6_exact : (q11EdgeS002G020082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G020082E0AtanP6 = N3.frac (77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8eeec2183ad0354f
  have hBridge2 : q11EdgeS002G020082E0AtanP5 = N3.frac (11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efe1278470dbced7
  have hBridge3 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80843769979 : Int) * (80843769979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6535715144417461660441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082E0AtanDown ^ 2) = (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanDown) := pow_two q11EdgeS002G020082E0AtanDown
  have hBridge10 : (q11EdgeS002G020082E0AtanDown ^ 2) = N3.frac (6535715144417461660441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11925197414116796935613651698800369619381091520478226719160705772701631783378077015160205992746512903877278201 : Int) * (6535715144417461660441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082E0AtanP5 * (q11EdgeS002G020082E0AtanDown ^ 2)) = N3.frac (77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082E0AtanP5 * (q11EdgeS002G020082E0AtanDown ^ 2)) = q11EdgeS002G020082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082E0AtanDown ^ 2) 5 q11EdgeS002G020082E0AtanP5 q11EdgeS002G020082E0AtanP6 q11EdgeS002G020082E0AtanP5_exact hBridge19
def q11EdgeS002G020082E0AtanSeries : QI := ⟨((1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Rat) / (6435 * 2 ^ 520)), ((1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G020082E0AtanShifted : QI := ⟨((1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Rat) / (6435 * 2 ^ 520)), ((1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G020082E0AtanPositive : QI := ⟨((630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151 : Rat) / (122737884521484375 * 2 ^ 520)), ((630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G020082E0AtanValue : QI := ⟨((823205135883 : Rat) / 549755813888), ((205801283971 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f2ae2f797ff47738 : q11EdgeS002G020082E0AtanSeries.lo = N3.frac (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84081cb1f1c827e0 : q11EdgeS002G020082E0AtanSeries.hi = N3.frac (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanSeries_exact : atser q11EdgeS002G020082E0AtanRatio = q11EdgeS002G020082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082E0AtanRatio q11EdgeS002G020082E0AtanDown q11EdgeS002G020082E0AtanUp q11EdgeS002G020082E0AtanH0 q11EdgeS002G020082E0AtanP6 q11EdgeS002G020082E0AtanSeries
    q11EdgeS002G020082E0AtanDown_exact q11EdgeS002G020082E0AtanUp_exact q11EdgeS002G020082E0AtanH0_exact q11EdgeS002G020082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E0AtanDown = N3.frac (80843769979) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082E0AtanUp = N3.frac (20210942495) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G020082E0AtanH0 = N3.frac (1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ad48facdd246eb3
  have hBridge7 : q11EdgeS002G020082E0AtanP6 = N3.frac (77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8eeec2183ad0354f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80843769979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80843769979 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (80843769979 : Int) * (1275917699172516895146858884411031015055904035618365979592269930138603316931484598954367363443840594389888645681059129347899 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (103149996984037874509743921075697940271414391681429002281996478438603646142335377020847939047718542297198795514863376050099555022924121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanH0) = N3.frac (103149996984037874509743921075697940271414391681429002281996478438603646142335377020847939047718542297198795514863376050099555022924121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80843769979 : Int) * (77939693339611101830446853883240597959635158466730894131581885568942356661929302560340067947779295262421701534642017128681153346641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6300938640581318245695391314120925824563161477845606729266606916338675428287190802548028221187499930053944481364390532859677204788271056290539 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanP6) = N3.frac (6300938640581318245695391314120925824563161477845606729266606916338675428287190802548028221187499930053944481364390532859677204788271056290539) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6300938640581318245695391314120925824563161477845606729266606916338675428287190802548028221187499930053944481364390532859677204788271056290539 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6300938640581318245695391314120925824563161477845606729266606916338675428287190802548028221187499930053944481364390532859677204788271056290539 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanP6) / (13 : Rat)) = N3.frac (6300938640581318245695391314120925824563161477845606729266606916338675428287190802548028221187499930053944481364390532859677204788271056290539) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((103149996984037874509743921075697940271414391681429002281996478438603646142335377020847939047718542297198795514863376050099555022924121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6300938640581318245695391314120925824563161477845606729266606916338675428287190802548028221187499930053944481364390532859677204788271056290539 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanH0) - ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanP6) / (13 : Rat))) = N3.frac (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((103149996984037874509743921075697940271414391681429002281996478438603646142335377020847939047718542297198795514863376050099555022924121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6300938640581318245695391314120925824563161477845606729266606916338675428287190802548028221187499930053944481364390532859677204788271056290539 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1621109030413271812482043849662668419945640340889388443048114142584174221126086289429414093557533403914109836109971530883355436170794163724170247190241598743653 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanH0) + ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanP6) / (13 : Rat))) = N3.frac (1621109030413271812482043849662668419945640340889388443048114142584174221126086289429414093557533403914109836109971530883355436170794163724170247190241598743653) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20210942495 : Int) * 1099511627776 - (80843769979 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G020082E0AtanUp - q11EdgeS002G020082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1621109030413271812482043849662668419945640340889388443048114142584174221126086289429414093557533403914109836109971530883355436170794163724170247190241598743653 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanH0) + ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G020082E0AtanUp - q11EdgeS002G020082E0AtanDown)) = N3.frac (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082E0AtanSeries.lo = N3.frac (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2ae2f797ff47738
  have hBridge52 : q11EdgeS002G020082E0AtanSeries.hi = N3.frac (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84081cb1f1c827e0
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanH0) - ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanP6) / (13 : Rat))) = q11EdgeS002G020082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanH0) + ((q11EdgeS002G020082E0AtanDown * q11EdgeS002G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G020082E0AtanUp - q11EdgeS002G020082E0AtanDown)) = q11EdgeS002G020082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_32147e9faaafbb2c : q11EdgeS002G020082E0AtanShifted.lo = N3.frac (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cddf77dc6567b61 : q11EdgeS002G020082E0AtanShifted.hi = N3.frac (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanShifted_exact : atanS q11EdgeS002G020082E0AtanReduced = q11EdgeS002G020082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082E0AtanReduced q11EdgeS002G020082E0AtanRatio q11EdgeS002G020082E0AtanIndex q11EdgeS002G020082E0AtanSeries q11EdgeS002G020082E0AtanShifted
    q11EdgeS002G020082E0AtanIndex_exact q11EdgeS002G020082E0AtanRatio_exact q11EdgeS002G020082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E0AtanSeries.lo = N3.frac (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2ae2f797ff47738
  have hBridge5 : q11EdgeS002G020082E0AtanSeries.hi = N3.frac (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84081cb1f1c827e0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082E0AtanSeries.lo) = N3.frac (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082E0AtanSeries.hi) = N3.frac (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082E0AtanShifted.lo = N3.frac (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32147e9faaafbb2c
  have hBridge17 : q11EdgeS002G020082E0AtanShifted.hi = N3.frac (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cddf77dc6567b61
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082E0AtanSeries.lo) = q11EdgeS002G020082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082E0AtanSeries.hi) = q11EdgeS002G020082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d2c774e09d79dfbb : q11EdgeS002G020082E0AtanPositive.lo = N3.frac (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c61c575a684c831 : q11EdgeS002G020082E0AtanPositive.hi = N3.frac (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082E0AtanPositive_exact : atanP q11EdgeS002G020082E0AtanMagnitude = q11EdgeS002G020082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082E0AtanMagnitude q11EdgeS002G020082E0AtanReduced q11EdgeS002G020082E0AtanShifted q11EdgeS002G020082E0AtanPositive
    q11EdgeS002G020082E0AtanReduced_exact q11EdgeS002G020082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E0AtanMagnitude = N3.frac (3006880008793959848161) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (3006880008793959848161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2785793201118959848160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082E0AtanShifted.lo = N3.frac (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32147e9faaafbb2c
  have hBridge24 : q11EdgeS002G020082E0AtanShifted.hi = N3.frac (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5cddf77dc6567b61
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1621109030433360264403327259671608998119359366066880672096163231939952896161275556568719285323007573687323406944385017185121687789126371447666467306187576026213 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082E0AtanShifted.hi) = N3.frac (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1621109030413265574552789674157605181508239361172822125518251075433512247185239114140740089238638881366170860485040777478318885424166632643737506801895871110043 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082E0AtanShifted.lo) = N3.frac (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082E0AtanPositive.lo = N3.frac (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2c774e09d79dfbb
  have hBridge46 : q11EdgeS002G020082E0AtanPositive.hi = N3.frac (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c61c575a684c831
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082E0AtanShifted.hi) = q11EdgeS002G020082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082E0AtanShifted.lo) = q11EdgeS002G020082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082E0AtanValue_exact : atanI q11EdgeS002G020082E0AtanArgument = q11EdgeS002G020082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082E0AtanArgument q11EdgeS002G020082E0AtanMagnitude q11EdgeS002G020082E0AtanPositive q11EdgeS002G020082E0AtanValue
    q11EdgeS002G020082E0AtanMagnitude_exact q11EdgeS002G020082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E0AtanArgument = N3.frac (3006880008793959848161) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (3006880008793959848161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006880008793959848161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082E0AtanPositive.lo = N3.frac (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2c774e09d79dfbb
  have hBridge10 : q11EdgeS002G020082E0AtanPositive.hi = N3.frac (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c61c575a684c831
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1646410271766 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117773214141666060505328991525182574871044859496785347174062011137794753355110707600738982722054502763851089681186977150924460912900492464835973384660378468587535535676850176 rfl
  have hInt13 : (630833312741929240737942463198047685723704893549637586100344657315256913805102888665543095465775946968388346389673922247061465900353447550643722471289412374546861463085031151 : Int) * 1099511627776 < ((1646410271766 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 303512157094567398165368522456529436019236971828957091232437587936177666242170907612737878160289362261468026566030003987961800004554957621127408116092312731412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G020082E0AtanPositive.lo) = N3.frac (1646410271766) 1099511627776 := root129_rdn_cert (1646410271766 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1646410271768 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117904035315819408624110295550771192773353179846779333687339293598019075645617349184203795866849834067881896590758386658975218326244931539204632847366749283696921888300204031 rfl
  have hInt17 : (630833312742312516532181030891211652863919648302736654931993182494118456978886570026314782440249489831465018460720472804388737491053028450980963844089040564082093714827075857 : Int) * 1099511627776 ≤ (1646410271768 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 303381335920414050046587218430940818116928651478963104719160305475953343951664266029273065015494030957437219656458594479911042591210518546758748653385941916303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G020082E0AtanPositive.hi) = N3.frac (1646410271768) 1099511627776 := root129_rup_cert (1646410271768 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082E0AtanValue.lo = N3.frac (823205135883) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G020082E0AtanValue.hi = N3.frac (205801283971) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646410271766 : Int) * 549755813888 = (823205135883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082E0AtanPositive.lo) = q11EdgeS002G020082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646410271768 : Int) * 137438953472 = (205801283971 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082E0AtanPositive.hi) = q11EdgeS002G020082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082E0 : EV := ⟨⟨((-40471023479 : Rat) / 1099511627776), ((-40471023147 : Rat) / 1099511627776)⟩, ⟨((1923062693015 : Rat) / 2199023255552), ((480765673323 : Rat) / 549755813888)⟩, ⟨((823205135883 : Rat) / 549755813888), ((205801283971 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G020082E0AtU_exact : edge q11EdgeS002G020082E0U q11EdgeS002G020082Y = q11EdgeS002G020082E0 := by
  refine q11Edge082_exact q11EdgeS002G020082E0U q11EdgeS002G020082Y q11EdgeS002G020082E0LogArgument q11EdgeS002G020082E0AtanArgument q11EdgeS002G020082E0LogValue q11EdgeS002G020082E0AtanValue q11EdgeS002G020082E0
    q11EdgeS002G020082E0LogArgument_exact q11EdgeS002G020082E0AtanArgument_exact q11EdgeS002G020082E0LogValue_exact q11EdgeS002G020082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082E0U = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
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
  have hInt17 : 0 < (1257456665819175445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257456665819175444999 rfl
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (3006880008793959848161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3006880008793959848161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082E0LogValue.lo = N3.frac (1923062693015) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082E0LogValue.hi = N3.frac (480765673323) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1923062693015 : Int) * (2199023255552 : Int) = (1923062693015 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.lo) = N3.frac (1923062693015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480765673323 : Int) * (549755813888 : Int) = (480765673323 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.hi) = N3.frac (480765673323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082E0AtanValue.lo = N3.frac (823205135883) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G020082E0AtanValue.hi = N3.frac (205801283971) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1923062693015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-275960562537 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.lo) - (1 : Rat)) = N3.frac (-275960562537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3006880008793959848161 : Int) * (-275960562537 : Int) * (2765176450985246508012158320640000 : Int) = (-829780298708040666626300664944457 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.lo) - (1 : Rat))) = N3.frac (-829780298708040666626300664944457) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (166176469410171064183422976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (823205135883 : Int) * (166176469410171064183422976 : Int) = (43749950854335832284140625 : Int) * 251491333163835089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082E0AtanValue.lo) = N3.frac (43749950854335832284140625) (166176469410171064183422976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (166176469410171064183422976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-829780298708040666626300664944457 : Int) * 166176469410171064183422976 + (43749950854335832284140625 : Int) * 2765176450985246508012158320640000) * (2765176450985246508012158320640000 : Int) = (-101781116491892417418200664944457 : Int) * 2765176450985246508012158320640000 * 166176469410171064183422976 := rfl
  have hBridge57 : ((q11EdgeS002G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E0AtanValue.lo)) = N3.frac (-101781116491892417418200664944457) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480765673323 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68990140565 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.hi) - (1 : Rat)) = N3.frac (-68990140565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138258822549262325400607916032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3006880008793959848161 : Int) * (-68990140565 : Int) * (138258822549262325400607916032000 : Int) = (-41489014893756745209518689350193 : Int) * 1257456665819175445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.hi) - (1 : Rat))) = N3.frac (-41489014893756745209518689350193) (138258822549262325400607916032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540073525583055958596124672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (205801283971 : Int) * (540073525583055958596124672 : Int) = (142187340276764178991953125 : Int) * 251491333163835089 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082E0AtanValue.hi) = N3.frac (142187340276764178991953125) (540073525583055958596124672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138258822549262325400607916032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540073525583055958596124672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138258822549262325400607916032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41489014893756745209518689350193 : Int) * 540073525583055958596124672 + (142187340276764178991953125 : Int) * 138258822549262325400607916032000) * (138258822549262325400607916032000 : Int) = (-5089055782905115387578689350193 : Int) * 138258822549262325400607916032000 * 540073525583055958596124672 := rfl
  have hBridge77 : ((q11EdgeS002G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E0AtanValue.hi)) = N3.frac (-5089055782905115387578689350193) (138258822549262325400607916032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2765176450985246508012158320640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-40471023479 : Int) * 2765176450985246508012158320640000 ≤ (-101781116491892417418200664944457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542493526205352570001153608122368 rfl
  have hInt80 : (-101781116491892417418200664944457 : Int) * 1099511627776 < ((-40471023479 : Int)+1) * 2765176450985246508012158320640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222682924779893938011004712517631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E0AtanValue.lo))) = N3.frac (-40471023479) 1099511627776 := root129_rdn_cert (-40471023479 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138258822549262325400607916032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-40471023147 : Int)-1) * 138258822549262325400607916032000 < (-5089055782905115387578689350193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101550447658561484283771178975231 rfl
  have hInt84 : (-5089055782905115387578689350193 : Int) * 1099511627776 ≤ (-40471023147 : Int) * 138258822549262325400607916032000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36708374890700841116836737056768 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E0AtanValue.hi))) = N3.frac (-40471023147) 1099511627776 := root129_rup_cert (-40471023147 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082E0.g.lo = N3.frac (-40471023479) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-40471023479 : Int) * 1099511627776 = (-40471023479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E0AtanValue.lo))) = q11EdgeS002G020082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082E0.g.hi = N3.frac (-40471023147) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-40471023147 : Int) * 1099511627776 = (-40471023147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082E0AtanValue.hi))) = q11EdgeS002G020082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082E0.l.lo = N3.frac (1923062693015) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1923062693015 : Int) * 2199023255552 = (1923062693015 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.lo) = q11EdgeS002G020082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082E0.l.hi = N3.frac (480765673323) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480765673323 : Int) * 549755813888 = (480765673323 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082E0LogValue.hi) = q11EdgeS002G020082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082E0.a.lo = N3.frac (823205135883) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823205135883 : Int) * 549755813888 = (823205135883 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G020082E0AtanValue.lo = q11EdgeS002G020082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082E0.a.hi = N3.frac (205801283971) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205801283971 : Int) * 137438953472 = (205801283971 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G020082E0AtanValue.hi = q11EdgeS002G020082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082E0_exact : edge (q11EdgeS002G020082X) q11EdgeS002G020082Y = q11EdgeS002G020082E0 := by
  rw [q11EdgeS002G020082E0U_exact]
  exact q11EdgeS002G020082E0AtU_exact

end Li2Lean.P0.Q11Data
end
