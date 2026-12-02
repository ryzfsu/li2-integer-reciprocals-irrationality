/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G000.Coordinates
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
def q11EdgeS004G000082E0U : Rat := ((479345753553444373081 : Rat) / 212877805902500845000)
def q11EdgeS004G000082E0LogArgument : Rat := ((243278851836380365075450424081021117432561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082E0AtanArgument : Rat := ((479345753553444373081 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082E0U_exact : q11EdgeS004G000082X = q11EdgeS004G000082E0U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082E0U = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479345753553444373081 : Int) * 212877805902500845000 = (479345753553444373081 : Int) * 212877805902500845000 := rfl
  have hBridge6 : q11EdgeS004G000082X = q11EdgeS004G000082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G000082E0LogArgument_exact : q11EdgeS004G000082E0U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082E0LogArgument := by
  have hBridge1 : q11EdgeS004G000082E0U = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479345753553444373081 : Int) * (479345753553444373081 : Int) * (45316960245862823602998225225714025000000 : Int) = (229772351449719428822550424081021117432561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082E0U * q11EdgeS004G000082E0U) = N3.frac (229772351449719428822550424081021117432561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0U ^ 2) = (q11EdgeS004G000082E0U * q11EdgeS004G000082E0U) := pow_two q11EdgeS004G000082E0U
  have hBridge8 : (q11EdgeS004G000082E0U ^ 2) = N3.frac (229772351449719428822550424081021117432561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((229772351449719428822550424081021117432561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (243278851836380365075450424081021117432561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082E0U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (243278851836380365075450424081021117432561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082E0LogArgument = N3.frac (243278851836380365075450424081021117432561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243278851836380365075450424081021117432561 : Int) * 45316960245862823602998225225714025000000 = (243278851836380365075450424081021117432561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082E0U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082E0AtanArgument_exact : q11EdgeS004G000082E0U / q11EdgeS004G000082Y = q11EdgeS004G000082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G000082E0U = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (479345753553444373081 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (479345753553444373081 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082E0U / q11EdgeS004G000082Y) = N3.frac (479345753553444373081) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082E0AtanArgument = N3.frac (479345753553444373081) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (479345753553444373081 : Int) * 116217470230000000000 = (479345753553444373081 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082E0U / q11EdgeS004G000082Y) = q11EdgeS004G000082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082E0LogK : Int := 3
def q11EdgeS004G000082E0LogDown : Rat := ((368912550807 : Rat) / 549755813888)
def q11EdgeS004G000082E0LogUp : Rat := ((737825101615 : Rat) / 1099511627776)
def q11EdgeS004G000082E0LogY : Rat := ((-180843263081 : Rat) / 918668364695)
theorem q11EdgeS004G000082E0LogK_exact : logRed q11EdgeS004G000082E0LogArgument = q11EdgeS004G000082E0LogK := by
  have hBridge1 : q11EdgeS004G000082E0LogArgument = N3.frac (243278851836380365075450424081021117432561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21817619796360017037070747679632820865041 : Int) * 243278851836380365075450424081021117432561 + (-117125364655183729619587918612067509663080 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082E0LogArgument.num = (243278851836380365075450424081021117432561 : Int) ∧ q11EdgeS004G000082E0LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (21817619796360017037070747679632820865041) (-117125364655183729619587918612067509663080) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 243278851836380365075450424081021117432561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (243278851836380365075450424081021117432561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 243278851836380365075450424081021117432561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (181267840983451294411992900902856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (243278851836380365075450424081021117432561 : Int) * 1 * (181267840983451294411992900902856100000000 : Int) = (243278851836380365075450424081021117432561 : Int) * 45316960245862823602998225225714025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082E0LogArgument / pow2z (2 : Int)) = N3.frac (243278851836380365075450424081021117432561) (181267840983451294411992900902856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (181267840983451294411992900902856100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181267840983451294411992900902856099999999 rfl
  have hInt41 : (4 : Int) * 181267840983451294411992900902856100000000 < (243278851836380365075450424081021117432561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4765191575335917578379668631638952297682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G000082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 243278851836380365075450424081021117432561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082E0LogArgument (2) he hBridge42
theorem q11EdgeS004G000082E0LogDown_exact : rdn (q11EdgeS004G000082E0LogArgument / pow2z q11EdgeS004G000082E0LogK) = q11EdgeS004G000082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogArgument = N3.frac (243278851836380365075450424081021117432561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (362535681966902588823985801805712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243278851836380365075450424081021117432561 : Int) * 1 * (362535681966902588823985801805712200000000 : Int) = (243278851836380365075450424081021117432561 : Int) * 45316960245862823602998225225714025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E0LogArgument / pow2z q11EdgeS004G000082E0LogK) = N3.frac (243278851836380365075450424081021117432561) (362535681966902588823985801805712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (362535681966902588823985801805712200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (737825101614 : Int) * 362535681966902588823985801805712200000000 ≤ (243278851836380365075450424081021117432561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164212036096651859920169085866104214414336 rfl
  have hInt18 : (243278851836380365075450424081021117432561 : Int) * 1099511627776 < ((737825101614 : Int)+1) * 362535681966902588823985801805712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198323645870250728903816715939607985585663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082E0LogArgument / pow2z q11EdgeS004G000082E0LogK)) = N3.frac (737825101614) 1099511627776 := root129_rdn_cert (737825101614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082E0LogDown = N3.frac (368912550807) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (737825101614 : Int) * 549755813888 = (368912550807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082E0LogArgument / pow2z q11EdgeS004G000082E0LogK)) = q11EdgeS004G000082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082E0LogUp_exact : rup (q11EdgeS004G000082E0LogArgument / pow2z q11EdgeS004G000082E0LogK) = q11EdgeS004G000082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogArgument = N3.frac (243278851836380365075450424081021117432561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (362535681966902588823985801805712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243278851836380365075450424081021117432561 : Int) * 1 * (362535681966902588823985801805712200000000 : Int) = (243278851836380365075450424081021117432561 : Int) * 45316960245862823602998225225714025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E0LogArgument / pow2z q11EdgeS004G000082E0LogK) = N3.frac (243278851836380365075450424081021117432561) (362535681966902588823985801805712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (362535681966902588823985801805712200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((737825101615 : Int)-1) * 362535681966902588823985801805712200000000 < (243278851836380365075450424081021117432561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164212036096651859920169085866104214414335 rfl
  have hInt18 : (243278851836380365075450424081021117432561 : Int) * 1099511627776 ≤ (737825101615 : Int) * 362535681966902588823985801805712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198323645870250728903816715939607985585664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082E0LogArgument / pow2z q11EdgeS004G000082E0LogK)) = N3.frac (737825101615) 1099511627776 := root129_rup_cert (737825101615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082E0LogUp = N3.frac (737825101615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (737825101615 : Int) * 1099511627776 = (737825101615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082E0LogArgument / pow2z q11EdgeS004G000082E0LogK)) = q11EdgeS004G000082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082E0LogY_exact : logCoordinate q11EdgeS004G000082E0LogDown = q11EdgeS004G000082E0LogY := by
  have hBridge1 : q11EdgeS004G000082E0LogDown = N3.frac (368912550807) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((368912550807 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-180843263081 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082E0LogDown - (1 : Rat)) = N3.frac (-180843263081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((368912550807 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (918668364695 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082E0LogDown + (1 : Rat)) = N3.frac (918668364695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-180843263081 : Int) * 549755813888 * (918668364695 : Int) = (-180843263081 : Int) * 549755813888 * (918668364695 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082E0LogDown - (1 : Rat)) / (q11EdgeS004G000082E0LogDown + (1 : Rat))) = N3.frac (-180843263081) (918668364695) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082E0LogDown = ((q11EdgeS004G000082E0LogDown - (1 : Rat)) / (q11EdgeS004G000082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082E0LogDown = N3.frac (-180843263081) (918668364695) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt23 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-180843263081 : Int) * 918668364695 = (-180843263081 : Int) * 918668364695 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082E0LogDown = q11EdgeS004G000082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082E0LogH0 : Rat := ((300626448352694851275797815403116555095618280502792691860681561022690174373728372295643089032817198012532982912931531939388 : Rat) / 296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125)
def q11EdgeS004G000082E0LogH1 : Rat := ((119990185720549331424042140439444730254289904371041613217555141553739311309034135552663671380891783 : Rat) / 351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125)
def q11EdgeS004G000082E0LogH2 : Rat := ((85691372049404564908641171711880934061951970113546670018298330303879733728 : Rat) / 416567901133143702406251257972223252426467063654849894911568943717158953125)
def q11EdgeS004G000082E0LogH3 : Rat := ((72705817127066979658571352030215563350233124022223 : Rat) / 493592190308824505193188324026315075793309207383125)
def q11EdgeS004G000082E0LogH4 : Rat := ((9577805779421294745386324 : Rat) / 83551204864847166721859475)
def q11EdgeS004G000082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082E0LogP1 : Rat := ((32704285801783777612561 : Rat) / 843951564291385522443025)
def q11EdgeS004G000082E0LogP2 : Rat := ((1069570309804755985692855090438673821024978721 : Rat) / 712254242869876630870401621971594625964371150625)
def q11EdgeS004G000082E0LogP3 : Rat := ((34979533096957157529049500657893611342437386357153409748891207314481 : Rat) / 601108082443208805781026346280264433515825488679437077794471780255640625)
def q11EdgeS004G000082E0LogP4 : Rat := ((1143980647615841698221845392853909395624320616888913378131036139225734842970149818502795841 : Rat) / 507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625)
def q11EdgeS004G000082E0LogP5 : Rat := ((37413070051338182574624756272444205735603654517549487019902592388359136092159192634377689360552762428762580158801 : Rat) / 428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625)
def q11EdgeS004G000082E0LogP6 : Rat := ((1223567735681121192147861329905542848895288187845532528793745755862333884740351365718667069900036319351284059155288824398960436032299361 : Rat) / 361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625)
theorem q11EdgeS004G000082E0LogH6_exact : hsum (q11EdgeS004G000082E0LogY ^ 2) 6 0 = q11EdgeS004G000082E0LogH6 := by
  have hBridge1 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt2 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge6 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge8 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082E0LogH5_exact : hsum (q11EdgeS004G000082E0LogY ^ 2) 5 1 = q11EdgeS004G000082E0LogH5 := by
  have hBridge1 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt2 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge6 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge8 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32704285801783777612561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 843951564291385522443025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH6)) = q11EdgeS004G000082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 5 0 q11EdgeS004G000082E0LogH6 q11EdgeS004G000082E0LogH5 q11EdgeS004G000082E0LogH6_exact hBridge32
theorem q11EdgeS004G000082E0LogH4_exact : hsum (q11EdgeS004G000082E0LogY ^ 2) 4 2 = q11EdgeS004G000082E0LogH4 := by
  have hBridge1 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt2 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge6 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge8 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogH4 = N3.frac (9577805779421294745386324) (83551204864847166721859475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9283467207205240746873275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32704285801783777612561 : Int) * (1 : Int) * (9283467207205240746873275 : Int) = (32704285801783777612561 : Int) * 843951564291385522443025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH5) = N3.frac (32704285801783777612561) (9283467207205240746873275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9283467207205240746873275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83551204864847166721859475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9283467207205240746873275 + (32704285801783777612561 : Int) * 9) * (83551204864847166721859475 : Int) = (9577805779421294745386324 : Int) * 9 * 9283467207205240746873275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH5)) = N3.frac (9577805779421294745386324) (83551204864847166721859475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83551204864847166721859475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83551204864847166721859475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9577805779421294745386324 : Int) * 83551204864847166721859475 = (9577805779421294745386324 : Int) * 83551204864847166721859475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH5)) = q11EdgeS004G000082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 4 1 q11EdgeS004G000082E0LogH5 q11EdgeS004G000082E0LogH4 q11EdgeS004G000082E0LogH5_exact hBridge32
theorem q11EdgeS004G000082E0LogH3_exact : hsum (q11EdgeS004G000082E0LogY ^ 2) 3 3 = q11EdgeS004G000082E0LogH3 := by
  have hBridge1 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt2 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge6 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge8 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogH3 = N3.frac (72705817127066979658571352030215563350233124022223) (493592190308824505193188324026315075793309207383125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E0LogH4 = N3.frac (9577805779421294745386324) (83551204864847166721859475) := rfl
  have hInt19 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83551204864847166721859475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70513170044117786456169760575187867970472743911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32704285801783777612561 : Int) * (9577805779421294745386324 : Int) * (70513170044117786456169760575187867970472743911875 : Int) = (313235297564170457485941636432527911394340015764 : Int) * 843951564291385522443025 * 83551204864847166721859475 := rfl
  have hBridge23 : ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH4) = N3.frac (313235297564170457485941636432527911394340015764) (70513170044117786456169760575187867970472743911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70513170044117786456169760575187867970472743911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493592190308824505193188324026315075793309207383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70513170044117786456169760575187867970472743911875 + (313235297564170457485941636432527911394340015764 : Int) * 7) * (493592190308824505193188324026315075793309207383125 : Int) = (72705817127066979658571352030215563350233124022223 : Int) * 7 * 70513170044117786456169760575187867970472743911875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH4)) = N3.frac (72705817127066979658571352030215563350233124022223) (493592190308824505193188324026315075793309207383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493592190308824505193188324026315075793309207383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493592190308824505193188324026315075793309207383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72705817127066979658571352030215563350233124022223 : Int) * 493592190308824505193188324026315075793309207383125 = (72705817127066979658571352030215563350233124022223 : Int) * 493592190308824505193188324026315075793309207383125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH4)) = q11EdgeS004G000082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 3 2 q11EdgeS004G000082E0LogH4 q11EdgeS004G000082E0LogH3 q11EdgeS004G000082E0LogH4_exact hBridge32
theorem q11EdgeS004G000082E0LogH2_exact : hsum (q11EdgeS004G000082E0LogY ^ 2) 2 4 = q11EdgeS004G000082E0LogH2 := by
  have hBridge1 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt2 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge6 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge8 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogH2 = N3.frac (85691372049404564908641171711880934061951970113546670018298330303879733728) (416567901133143702406251257972223252426467063654849894911568943717158953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E0LogH3 = N3.frac (72705817127066979658571352030215563350233124022223) (493592190308824505193188324026315075793309207383125) := rfl
  have hInt19 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493592190308824505193188324026315075793309207383125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (416567901133143702406251257972223252426467063654849894911568943717158953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32704285801783777612561 : Int) * (72705817127066979658571352030215563350233124022223 : Int) * (416567901133143702406251257972223252426467063654849894911568943717158953125 : Int) = (2377791822775824427390920117436283576658557382576691035984541560447943103 : Int) * 843951564291385522443025 * 493592190308824505193188324026315075793309207383125 := rfl
  have hBridge23 : ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH3) = N3.frac (2377791822775824427390920117436283576658557382576691035984541560447943103) (416567901133143702406251257972223252426467063654849894911568943717158953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (416567901133143702406251257972223252426467063654849894911568943717158953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (416567901133143702406251257972223252426467063654849894911568943717158953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 416567901133143702406251257972223252426467063654849894911568943717158953125 + (2377791822775824427390920117436283576658557382576691035984541560447943103 : Int) * 5) * (416567901133143702406251257972223252426467063654849894911568943717158953125 : Int) = (85691372049404564908641171711880934061951970113546670018298330303879733728 : Int) * 5 * 416567901133143702406251257972223252426467063654849894911568943717158953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH3)) = N3.frac (85691372049404564908641171711880934061951970113546670018298330303879733728) (416567901133143702406251257972223252426467063654849894911568943717158953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (416567901133143702406251257972223252426467063654849894911568943717158953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (416567901133143702406251257972223252426467063654849894911568943717158953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85691372049404564908641171711880934061951970113546670018298330303879733728 : Int) * 416567901133143702406251257972223252426467063654849894911568943717158953125 = (85691372049404564908641171711880934061951970113546670018298330303879733728 : Int) * 416567901133143702406251257972223252426467063654849894911568943717158953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH3)) = q11EdgeS004G000082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 2 3 q11EdgeS004G000082E0LogH3 q11EdgeS004G000082E0LogH2 q11EdgeS004G000082E0LogH3_exact hBridge32
theorem q11EdgeS004G000082E0LogH1_exact : hsum (q11EdgeS004G000082E0LogY ^ 2) 1 5 = q11EdgeS004G000082E0LogH1 := by
  have hBridge1 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt2 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge6 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge8 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogH1 = N3.frac (119990185720549331424042140439444730254289904371041613217555141553739311309034135552663671380891783) (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E0LogH2 = N3.frac (85691372049404564908641171711880934061951970113546670018298330303879733728) (416567901133143702406251257972223252426467063654849894911568943717158953125) := rfl
  have hInt19 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (416567901133143702406251257972223252426467063654849894911568943717158953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32704285801783777612561 : Int) * (85691372049404564908641171711880934061951970113546670018298330303879733728 : Int) * (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 : Int) = (2802475122250712961648215049846580231487880758386212097233312527050375534481718651465004228157408 : Int) * 843951564291385522443025 * 416567901133143702406251257972223252426467063654849894911568943717158953125 := rfl
  have hBridge23 : ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH2) = N3.frac (2802475122250712961648215049846580231487880758386212097233312527050375534481718651465004228157408) (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 + (2802475122250712961648215049846580231487880758386212097233312527050375534481718651465004228157408 : Int) * 3) * (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 : Int) = (119990185720549331424042140439444730254289904371041613217555141553739311309034135552663671380891783 : Int) * 3 * 351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH2)) = N3.frac (119990185720549331424042140439444730254289904371041613217555141553739311309034135552663671380891783) (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119990185720549331424042140439444730254289904371041613217555141553739311309034135552663671380891783 : Int) * 351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 = (119990185720549331424042140439444730254289904371041613217555141553739311309034135552663671380891783 : Int) * 351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH2)) = q11EdgeS004G000082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 1 4 q11EdgeS004G000082E0LogH2 q11EdgeS004G000082E0LogH1 q11EdgeS004G000082E0LogH2_exact hBridge32
theorem q11EdgeS004G000082E0LogH0_exact : hsum (q11EdgeS004G000082E0LogY ^ 2) 0 6 = q11EdgeS004G000082E0LogH0 := by
  have hBridge1 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt2 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge6 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge8 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082E0LogH0 = N3.frac (300626448352694851275797815403116555095618280502792691860681561022690174373728372295643089032817198012532982912931531939388) (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082E0LogH1 = N3.frac (119990185720549331424042140439444730254289904371041613217555141553739311309034135552663671380891783) (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125) := rfl
  have hInt19 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32704285801783777612561 : Int) * (119990185720549331424042140439444730254289904371041613217555141553739311309034135552663671380891783 : Int) * (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 : Int) = (3924193327213960074906147632100340675129532700930724054407322533762938987639924003879254918104948384123585606754842486263 : Int) * 843951564291385522443025 * 351563131794895855387181776168794450068406070837966203360965487080066807323657250703596001458203125 := rfl
  have hBridge23 : ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH1) = N3.frac (3924193327213960074906147632100340675129532700930724054407322533762938987639924003879254918104948384123585606754842486263) (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 + (3924193327213960074906147632100340675129532700930724054407322533762938987639924003879254918104948384123585606754842486263 : Int) * 1) * (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 : Int) = (300626448352694851275797815403116555095618280502792691860681561022690174373728372295643089032817198012532982912931531939388 : Int) * 1 * 296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH1)) = N3.frac (300626448352694851275797815403116555095618280502792691860681561022690174373728372295643089032817198012532982912931531939388) (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (300626448352694851275797815403116555095618280502792691860681561022690174373728372295643089032817198012532982912931531939388 : Int) * 296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 = (300626448352694851275797815403116555095618280502792691860681561022690174373728372295643089032817198012532982912931531939388 : Int) * 296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082E0LogY ^ 2) * q11EdgeS004G000082E0LogH1)) = q11EdgeS004G000082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 0 5 q11EdgeS004G000082E0LogH1 q11EdgeS004G000082E0LogH0 q11EdgeS004G000082E0LogH1_exact hBridge32
theorem q11EdgeS004G000082E0LogP0_exact : (q11EdgeS004G000082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082E0LogP0 := by
  have hBridge1 : q11EdgeS004G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082E0LogP1_exact : (q11EdgeS004G000082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082E0LogP1 := by
  have hBridge1 : q11EdgeS004G000082E0LogP1 = N3.frac (32704285801783777612561) (843951564291385522443025) := rfl
  have hBridge2 : q11EdgeS004G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt4 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge8 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge10 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32704285801783777612561 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 1 * 843951564291385522443025 := rfl
  have hBridge15 : (q11EdgeS004G000082E0LogP0 * (q11EdgeS004G000082E0LogY ^ 2)) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32704285801783777612561 : Int) * 843951564291385522443025 = (32704285801783777612561 : Int) * 843951564291385522443025 := rfl
  have hBridge19 : (q11EdgeS004G000082E0LogP0 * (q11EdgeS004G000082E0LogY ^ 2)) = q11EdgeS004G000082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 0 q11EdgeS004G000082E0LogP0 q11EdgeS004G000082E0LogP1 q11EdgeS004G000082E0LogP0_exact hBridge19
theorem q11EdgeS004G000082E0LogP2_exact : (q11EdgeS004G000082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082E0LogP2 := by
  have hBridge1 : q11EdgeS004G000082E0LogP2 = N3.frac (1069570309804755985692855090438673821024978721) (712254242869876630870401621971594625964371150625) := rfl
  have hBridge2 : q11EdgeS004G000082E0LogP1 = N3.frac (32704285801783777612561) (843951564291385522443025) := rfl
  have hBridge3 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt4 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge8 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge10 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge9.trans hBridge8
  have hInt11 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712254242869876630870401621971594625964371150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32704285801783777612561 : Int) * (32704285801783777612561 : Int) * (712254242869876630870401621971594625964371150625 : Int) = (1069570309804755985692855090438673821024978721 : Int) * 843951564291385522443025 * 843951564291385522443025 := rfl
  have hBridge15 : (q11EdgeS004G000082E0LogP1 * (q11EdgeS004G000082E0LogY ^ 2)) = N3.frac (1069570309804755985692855090438673821024978721) (712254242869876630870401621971594625964371150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712254242869876630870401621971594625964371150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712254242869876630870401621971594625964371150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1069570309804755985692855090438673821024978721 : Int) * 712254242869876630870401621971594625964371150625 = (1069570309804755985692855090438673821024978721 : Int) * 712254242869876630870401621971594625964371150625 := rfl
  have hBridge19 : (q11EdgeS004G000082E0LogP1 * (q11EdgeS004G000082E0LogY ^ 2)) = q11EdgeS004G000082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 1 q11EdgeS004G000082E0LogP1 q11EdgeS004G000082E0LogP2 q11EdgeS004G000082E0LogP1_exact hBridge19
theorem q11EdgeS004G000082E0LogP3_exact : (q11EdgeS004G000082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082E0LogP3 := by
  have hBridge1 : q11EdgeS004G000082E0LogP3 = N3.frac (34979533096957157529049500657893611342437386357153409748891207314481) (601108082443208805781026346280264433515825488679437077794471780255640625) := rfl
  have hBridge2 : q11EdgeS004G000082E0LogP2 = N3.frac (1069570309804755985692855090438673821024978721) (712254242869876630870401621971594625964371150625) := rfl
  have hBridge3 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt4 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge8 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge10 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge9.trans hBridge8
  have hInt11 : (712254242869876630870401621971594625964371150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (601108082443208805781026346280264433515825488679437077794471780255640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1069570309804755985692855090438673821024978721 : Int) * (32704285801783777612561 : Int) * (601108082443208805781026346280264433515825488679437077794471780255640625 : Int) = (34979533096957157529049500657893611342437386357153409748891207314481 : Int) * 712254242869876630870401621971594625964371150625 * 843951564291385522443025 := rfl
  have hBridge15 : (q11EdgeS004G000082E0LogP2 * (q11EdgeS004G000082E0LogY ^ 2)) = N3.frac (34979533096957157529049500657893611342437386357153409748891207314481) (601108082443208805781026346280264433515825488679437077794471780255640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601108082443208805781026346280264433515825488679437077794471780255640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (601108082443208805781026346280264433515825488679437077794471780255640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34979533096957157529049500657893611342437386357153409748891207314481 : Int) * 601108082443208805781026346280264433515825488679437077794471780255640625 = (34979533096957157529049500657893611342437386357153409748891207314481 : Int) * 601108082443208805781026346280264433515825488679437077794471780255640625 := rfl
  have hBridge19 : (q11EdgeS004G000082E0LogP2 * (q11EdgeS004G000082E0LogY ^ 2)) = q11EdgeS004G000082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 2 q11EdgeS004G000082E0LogP2 q11EdgeS004G000082E0LogP3 q11EdgeS004G000082E0LogP2_exact hBridge19
theorem q11EdgeS004G000082E0LogP4_exact : (q11EdgeS004G000082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082E0LogP4 := by
  have hBridge1 : q11EdgeS004G000082E0LogP4 = N3.frac (1143980647615841698221845392853909395624320616888913378131036139225734842970149818502795841) (507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625) := rfl
  have hBridge2 : q11EdgeS004G000082E0LogP3 = N3.frac (34979533096957157529049500657893611342437386357153409748891207314481) (601108082443208805781026346280264433515825488679437077794471780255640625) := rfl
  have hBridge3 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt4 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge8 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge10 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge9.trans hBridge8
  have hInt11 : (601108082443208805781026346280264433515825488679437077794471780255640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34979533096957157529049500657893611342437386357153409748891207314481 : Int) * (32704285801783777612561 : Int) * (507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625 : Int) = (1143980647615841698221845392853909395624320616888913378131036139225734842970149818502795841 : Int) * 601108082443208805781026346280264433515825488679437077794471780255640625 * 843951564291385522443025 := rfl
  have hBridge15 : (q11EdgeS004G000082E0LogP3 * (q11EdgeS004G000082E0LogY ^ 2)) = N3.frac (1143980647615841698221845392853909395624320616888913378131036139225734842970149818502795841) (507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1143980647615841698221845392853909395624320616888913378131036139225734842970149818502795841 : Int) * 507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625 = (1143980647615841698221845392853909395624320616888913378131036139225734842970149818502795841 : Int) * 507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625 := rfl
  have hBridge19 : (q11EdgeS004G000082E0LogP3 * (q11EdgeS004G000082E0LogY ^ 2)) = q11EdgeS004G000082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 3 q11EdgeS004G000082E0LogP3 q11EdgeS004G000082E0LogP4 q11EdgeS004G000082E0LogP3_exact hBridge19
theorem q11EdgeS004G000082E0LogP5_exact : (q11EdgeS004G000082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082E0LogP5 := by
  have hBridge1 : q11EdgeS004G000082E0LogP5 = N3.frac (37413070051338182574624756272444205735603654517549487019902592388359136092159192634377689360552762428762580158801) (428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625) := rfl
  have hBridge2 : q11EdgeS004G000082E0LogP4 = N3.frac (1143980647615841698221845392853909395624320616888913378131036139225734842970149818502795841) (507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625) := rfl
  have hBridge3 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt4 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge8 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge10 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge9.trans hBridge8
  have hInt11 : (507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1143980647615841698221845392853909395624320616888913378131036139225734842970149818502795841 : Int) * (32704285801783777612561 : Int) * (428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625 : Int) = (37413070051338182574624756272444205735603654517549487019902592388359136092159192634377689360552762428762580158801 : Int) * 507306106486141205464908767920338311787021747240932472382345580202116605084642497407786437890625 * 843951564291385522443025 := rfl
  have hBridge15 : (q11EdgeS004G000082E0LogP4 * (q11EdgeS004G000082E0LogY ^ 2)) = N3.frac (37413070051338182574624756272444205735603654517549487019902592388359136092159192634377689360552762428762580158801) (428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37413070051338182574624756272444205735603654517549487019902592388359136092159192634377689360552762428762580158801 : Int) * 428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625 = (37413070051338182574624756272444205735603654517549487019902592388359136092159192634377689360552762428762580158801 : Int) * 428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625 := rfl
  have hBridge19 : (q11EdgeS004G000082E0LogP4 * (q11EdgeS004G000082E0LogY ^ 2)) = q11EdgeS004G000082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 4 q11EdgeS004G000082E0LogP4 q11EdgeS004G000082E0LogP5 q11EdgeS004G000082E0LogP4_exact hBridge19
theorem q11EdgeS004G000082E0LogP6_exact : (q11EdgeS004G000082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082E0LogP6 := by
  have hBridge1 : q11EdgeS004G000082E0LogP6 = N3.frac (1223567735681121192147861329905542848895288187845532528793745755862333884740351365718667069900036319351284059155288824398960436032299361) (361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625) := rfl
  have hBridge2 : q11EdgeS004G000082E0LogP5 = N3.frac (37413070051338182574624756272444205735603654517549487019902592388359136092159192634377689360552762428762580158801) (428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625) := rfl
  have hBridge3 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hInt4 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge8 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge10 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge9.trans hBridge8
  have hInt11 : (428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37413070051338182574624756272444205735603654517549487019902592388359136092159192634377689360552762428762580158801 : Int) * (32704285801783777612561 : Int) * (361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625 : Int) = (1223567735681121192147861329905542848895288187845532528793745755862333884740351365718667069900036319351284059155288824398960436032299361 : Int) * 428141782143551069553956230549806947215712478790565610110063836203358204020329651214666427293957070170864931177744140625 * 843951564291385522443025 := rfl
  have hBridge15 : (q11EdgeS004G000082E0LogP5 * (q11EdgeS004G000082E0LogY ^ 2)) = N3.frac (1223567735681121192147861329905542848895288187845532528793745755862333884740351365718667069900036319351284059155288824398960436032299361) (361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1223567735681121192147861329905542848895288187845532528793745755862333884740351365718667069900036319351284059155288824398960436032299361 : Int) * 361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625 = (1223567735681121192147861329905542848895288187845532528793745755862333884740351365718667069900036319351284059155288824398960436032299361 : Int) * 361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625 := rfl
  have hBridge19 : (q11EdgeS004G000082E0LogP5 * (q11EdgeS004G000082E0LogY ^ 2)) = q11EdgeS004G000082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0LogY ^ 2) 5 q11EdgeS004G000082E0LogP5 q11EdgeS004G000082E0LogP6 q11EdgeS004G000082E0LogP5_exact hBridge19
def q11EdgeS004G000082E0LogPositive : QI := ⟨((923879467633 : Rat) / 549755813888), ((1847758938319 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082E0LogPositive_exact : logPos q11EdgeS004G000082E0LogArgument q11EdgeS004G000082E0LogK = q11EdgeS004G000082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082E0LogArgument q11EdgeS004G000082E0LogK q11EdgeS004G000082E0LogDown q11EdgeS004G000082E0LogUp q11EdgeS004G000082E0LogY q11EdgeS004G000082E0LogH0 q11EdgeS004G000082E0LogP6 q11EdgeS004G000082E0LogPositive
    q11EdgeS004G000082E0LogDown_exact q11EdgeS004G000082E0LogUp_exact q11EdgeS004G000082E0LogY_exact q11EdgeS004G000082E0LogH0_exact q11EdgeS004G000082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E0LogDown = N3.frac (368912550807) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082E0LogUp = N3.frac (737825101615) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082E0LogY = N3.frac (-180843263081) (918668364695) := rfl
  have hBridge7 : q11EdgeS004G000082E0LogH0 = N3.frac (300626448352694851275797815403116555095618280502792691860681561022690174373728372295643089032817198012532982912931531939388) (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125) := rfl
  have hBridge8 : q11EdgeS004G000082E0LogP6 = N3.frac (1223567735681121192147861329905542848895288187845532528793745755862333884740351365718667069900036319351284059155288824398960436032299361) (361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (368912550807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368912550806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (918668364695 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918668364694 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-180843263081 : Int) * 1 < (0 : Int) * 918668364695 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180843263080 rfl
  have hBridge16 : q11EdgeS004G000082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082E0LogY) = N3.frac (180843263081) (918668364695) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-180843263081) (918668364695))
  have hInt18 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-180843263081 : Int) * (300626448352694851275797815403116555095618280502792691860681561022690174373728372295643089032817198012532982912931531939388 : Int) * (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 : Int) = (-54366267888553054064583272819110881240463327811319391729365402939992114614621924445894895060041266382761772564112954747455098230134428 : Int) * 918668364695 * 296702255025480891200891667771016214420488747801861967806274238488927235386088448291763834114712249628409397306176689453125 := rfl
  have hBridge22 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0) = N3.frac (-54366267888553054064583272819110881240463327811319391729365402939992114614621924445894895060041266382761772564112954747455098230134428) (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-54366267888553054064583272819110881240463327811319391729365402939992114614621924445894895060041266382761772564112954747455098230134428 : Int) * (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 : Int) = (-108732535777106108129166545638221762480926655622638783458730805879984229229243848891789790120082532765523545128225909494910196460268856 : Int) * 1 * 272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) = N3.frac (-108732535777106108129166545638221762480926655622638783458730805879984229229243848891789790120082532765523545128225909494910196460268856) (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331943291617380704257324861859111783628458286112669341557361530138194178065126455083756809939509615675399990752529215251671972773150263177272670189208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180843263081 : Int) * (1223567735681121192147861329905542848895288187845532528793745755862333884740351365718667069900036319351284059155288824398960436032299361 : Int) * (331943291617380704257324861859111783628458286112669341557361530138194178065126455083756809939509615675399990752529215251671972773150263177272670189208984375 : Int) = (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241 : Int) * 918668364695 * 361330926778551514533520563529838708993815295202619725121546496597023736119637356403631253420397411821861528189442967647473174833477129150390625 := rfl
  have hBridge32 : ((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) = N3.frac (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241) (331943291617380704257324861859111783628458286112669341557361530138194178065126455083756809939509615675399990752529215251671972773150263177272670189208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (918668364695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-180843263081 : Int) * (-180843263081 : Int) * (843951564291385522443025 : Int) = (32704285801783777612561 : Int) * 918668364695 * 918668364695 := rfl
  have hBridge37 : (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) = N3.frac (32704285801783777612561) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082E0LogY ^ 2) = (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogY) := pow_two q11EdgeS004G000082E0LogY
  have hBridge39 : (q11EdgeS004G000082E0LogY ^ 2) = N3.frac (32704285801783777612561) (843951564291385522443025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 843951564291385522443025 - (32704285801783777612561 : Int) * 1) * (843951564291385522443025 : Int) = (811247278489601744830464 : Int) * 1 * 843951564291385522443025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2)) = N3.frac (811247278489601744830464) (843951564291385522443025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (331943291617380704257324861859111783628458286112669341557361530138194178065126455083756809939509615675399990752529215251671972773150263177272670189208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (843951564291385522443025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (319080031759387825275442823934939574282674680386356740783948619540561040112282609325867971771338037274099506242160371967745337140127558874116915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (811247278489601744830464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241 : Int) * 843951564291385522443025 * (319080031759387825275442823934939574282674680386356740783948619540561040112282609325867971771338037274099506242160371967745337140127558874116915200000000000 : Int) = (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241 : Int) * 331943291617380704257324861859111783628458286112669341557361530138194178065126455083756809939509615675399990752529215251671972773150263177272670189208984375 * (811247278489601744830464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))) = N3.frac (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241) (319080031759387825275442823934939574282674680386356740783948619540561040112282609325867971771338037274099506242160371967745337140127558874116915200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (319080031759387825275442823934939574282674680386356740783948619540561040112282609325867971771338037274099506242160371967745337140127558874116915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241 : Int) * (159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000 : Int) = (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241 : Int) * 1 * 319080031759387825275442823934939574282674680386356740783948619540561040112282609325867971771338037274099506242160371967745337140127558874116915200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2)))) = N3.frac (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241) (159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G000082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G000082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G000082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((737825101615 : Int) * 549755813888 - (368912550807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G000082E0LogUp - q11EdgeS004G000082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (737825101614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (368912550807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (737825101614 : Int) = (1 : Int) * 1099511627776 * (368912550807 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082E0LogUp - q11EdgeS004G000082E0LogDown) / q11EdgeS004G000082E0LogDown) = N3.frac (1) (737825101614) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2456916244547286254620909744299034721976595038974946904036404370462320008864576091809183382639302887010566198064634864151639095978982203330700247040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-108732535777106108129166545638221762480926655622638783458730805879984229229243848891789790120082532765523545128225909494910196460268856 : Int) * 159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000 - (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241 : Int) * 272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875) * (2456916244547286254620909744299034721976595038974946904036404370462320008864576091809183382639302887010566198064634864151639095978982203330700247040000000000 : Int) = (-980099711545959145734015900477604834934280793173652049584025561964997574879516187936734004517679947980971873738415607723493493827795901871072811378220558769 : Int) * 272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 * 159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) = N3.frac (-980099711545959145734015900477604834934280793173652049584025561964997574879516187936734004517679947980971873738415607723493493827795901871072811378220558769) (2456916244547286254620909744299034721976595038974946904036404370462320008864576091809183382639302887010566198064634864151639095978982203330700247040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2456916244547286254620909744299034721976595038974946904036404370462320008864576091809183382639302887010566198064634864151639095978982203330700247040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-980099711545959145734015900477604834934280793173652049584025561964997574879516187936734004517679947980971873738415607723493493827795901871072811378220558769 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2456916244547286254620909744299034721976595038974946904036404370462320008864576091809183382639302887010566198064634864151639095978982203330700247040000000000) * (119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 : Int) = (201607128505550906576649037949351328431389740534355703064280703822623613802666806150984931765434701047505047898144158862142164460766240384399789586096365050941084723 : Int) * 2456916244547286254620909744299034721976595038974946904036404370462320008864576091809183382639302887010566198064634864151639095978982203330700247040000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) + ((q11EdgeS004G000082E0LogK : Rat) * L2.lo)) = N3.frac (201607128505550906576649037949351328431389740534355703064280703822623613802666806150984931765434701047505047898144158862142164460766240384399789586096365050941084723) (119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4094860407578810424368182907165057869960991731624911506727340617437200014774293486348638971065504811684276996774391440252731826631637005551167078400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-108732535777106108129166545638221762480926655622638783458730805879984229229243848891789790120082532765523545128225909494910196460268856 : Int) * 159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000 + (221273981921204470476640037935614618302888831975861385695190571314839244736760093407038553554583684471899194364981463503320413836299585154671191241 : Int) * 272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875) * (4094860407578810424368182907165057869960991731624911506727340617437200014774293486348638971065504811684276996774391440252731826631637005551167078400000000000 : Int) = (-1633499507884534170934863682995152777528917582407793374545824804255213297304112416740871879301487497499657320006534035470107363209211926188409314357246447577 : Int) * 272570975425577375875494363157050701419999875045784809840704691233329211196985211744824747723305955406615482437235877522631197607421875 * 159540015879693912637721411967469787141337340193178370391974309770280520056141304662933985885669018637049753121080185983872668570063779437058457600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) = N3.frac (-1633499507884534170934863682995152777528917582407793374545824804255213297304112416740871879301487497499657320006534035470107363209211926188409314357246447577) (4094860407578810424368182907165057869960991731624911506727340617437200014774293486348638971065504811684276996774391440252731826631637005551167078400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4094860407578810424368182907165057869960991731624911506727340617437200014774293486348638971065504811684276996774391440252731826631637005551167078400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (737825101614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12284581222736431273104548721495173609882975194874734520182021852311600044322880459045916913196514435052830990323174320758195479894911016653501235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1633499507884534170934863682995152777528917582407793374545824804255213297304112416740871879301487497499657320006534035470107363209211926188409314357246447577 : Int) * 737825101614 + (1 : Int) * 4094860407578810424368182907165057869960991731624911506727340617437200014774293486348638971065504811684276996774391440252731826631637005551167078400000000000) * (12284581222736431273104548721495173609882975194874734520182021852311600044322880459045916913196514435052830990323174320758195479894911016653501235200000000000 : Int) = (-4900498523636952792978220567046930365901001563942843089345623998388119456450066290332233010373942920748244144403979736574017158547137111989680346271739342731 : Int) * 4094860407578810424368182907165057869960991731624911506727340617437200014774293486348638971065504811684276996774391440252731826631637005551167078400000000000 * 737825101614 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) + ((q11EdgeS004G000082E0LogUp - q11EdgeS004G000082E0LogDown) / q11EdgeS004G000082E0LogDown)) = N3.frac (-4900498523636952792978220567046930365901001563942843089345623998388119456450066290332233010373942920748244144403979736574017158547137111989680346271739342731) (12284581222736431273104548721495173609882975194874734520182021852311600044322880459045916913196514435052830990323174320758195479894911016653501235200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12284581222736431273104548721495173609882975194874734520182021852311600044322880459045916913196514435052830990323174320758195479894911016653501235200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4900498523636952792978220567046930365901001563942843089345623998388119456450066290332233010373942920748244144403979736574017158547137111989680346271739342731 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 12284581222736431273104548721495173609882975194874734520182021852311600044322880459045916913196514435052830990323174320758195479894911016653501235200000000000) * (119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 : Int) = (201607128838488825870874747705301554042617436316483658917836882895099127684581461570012000245390027810529979294898922976874672308059325543852507330813632474417261517 : Int) * 12284581222736431273104548721495173609882975194874734520182021852311600044322880459045916913196514435052830990323174320758195479894911016653501235200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) + ((q11EdgeS004G000082E0LogUp - q11EdgeS004G000082E0LogDown) / q11EdgeS004G000082E0LogDown)) + ((q11EdgeS004G000082E0LogK : Rat) * L2.hi)) = N3.frac (201607128838488825870874747705301554042617436316483658917836882895099127684581461570012000245390027810529979294898922976874672308059325543852507330813632474417261517) (119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1847758935266 : Int) * 119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 ≤ (201607128505550906576649037949351328431389740534355703064280703822623613802666806150984931765434701047505047898144158862142164460766240384399789586096365050941084723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85004727854299459076149243514815503658731841893569791912069574266034670198890440390568878013183112414970894302727758130647486643505010770006066756949224460856066048 rfl
  have hInt115 : (201607128505550906576649037949351328431389740534355703064280703822623613802666806150984931765434701047505047898144158862142164460766240384399789586096365050941084723 : Int) * 1099511627776 < ((1847758935266 : Int)+1) * 119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34961885648986002575262365093535801125281587743878787386582982885445798983950189092301404342251598864841908337146991095506766089843729627000781243050775539143933951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) + ((q11EdgeS004G000082E0LogK : Rat) * L2.lo))) = N3.frac (1847758935266) 1099511627776 := root129_rdn_cert (1847758935266 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1847758938319 : Int)-1) * 119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 < (201607128838488825870874747705301554042617436316483658917836882895099127684581461570012000245390027810529979294898922976874672308059325543852507330813632474417261517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16013907375697710281676034262041634030982778059527702664963294153710151453880685271570486201963616142857213077444445907781843481995519906268300437937887588953096191 rfl
  have hInt119 : (201607128838488825870874747705301554042617436316483658917836882895099127684581461570012000245390027810529979294898922976874672308059325543852507330813632474417261517 : Int) * 1099511627776 ≤ (1847758938319 : Int) * 119966613503285461651411608608351304784013429637448579298652557151480469182840629482870282355434711279812802639874749226154252733348740397006848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103952706127587751369735574346309670753030651577920876633689262997770317728959944211299796153471095136955589562430303318372409251353220490738547562062112411046903808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) + ((q11EdgeS004G000082E0LogUp - q11EdgeS004G000082E0LogDown) / q11EdgeS004G000082E0LogDown)) + ((q11EdgeS004G000082E0LogK : Rat) * L2.hi))) = N3.frac (1847758938319) 1099511627776 := root129_rup_cert (1847758938319 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082E0LogPositive.lo = N3.frac (923879467633) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G000082E0LogPositive.hi = N3.frac (1847758938319) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1847758935266 : Int) * 549755813888 = (923879467633 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) + ((q11EdgeS004G000082E0LogK : Rat) * L2.lo))) = q11EdgeS004G000082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1847758938319 : Int) * 1099511627776 = (1847758938319 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082E0LogY * q11EdgeS004G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082E0LogY) * q11EdgeS004G000082E0LogP6) / ((1 : Rat) - (q11EdgeS004G000082E0LogY ^ 2))))) + ((q11EdgeS004G000082E0LogUp - q11EdgeS004G000082E0LogDown) / q11EdgeS004G000082E0LogDown)) + ((q11EdgeS004G000082E0LogK : Rat) * L2.hi))) = q11EdgeS004G000082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082E0LogValue : QI := ⟨((923879467633 : Rat) / 549755813888), ((1847758938319 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082E0LogValue_exact : logI q11EdgeS004G000082E0LogArgument = q11EdgeS004G000082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082E0LogArgument q11EdgeS004G000082E0LogK q11EdgeS004G000082E0LogPositive q11EdgeS004G000082E0LogValue q11EdgeS004G000082E0LogK_exact q11EdgeS004G000082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E0LogArgument = N3.frac (243278851836380365075450424081021117432561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (243278851836380365075450424081021117432561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243278851836380365075450424081021117432560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082E0LogPositive.lo = N3.frac (923879467633) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G000082E0LogPositive.hi = N3.frac (1847758938319) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G000082E0LogValue.lo = N3.frac (923879467633) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G000082E0LogValue.hi = N3.frac (1847758938319) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (923879467633 : Int) * 549755813888 = (923879467633 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G000082E0LogPositive.lo = q11EdgeS004G000082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1847758938319 : Int) * 1099511627776 = (1847758938319 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G000082E0LogPositive.hi = q11EdgeS004G000082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082E0AtanMagnitude : Rat := ((479345753553444373081 : Rat) / 116217470230000000000)
def q11EdgeS004G000082E0AtanReduced : Rat := ((116217470230000000000 : Rat) / 479345753553444373081)
def q11EdgeS004G000082E0AtanRatio : Rat := ((-14475872633444373081 : Rat) / 2033600484443777492324)
def q11EdgeS004G000082E0AtanDown : Rat := ((-7826704609 : Rat) / 1099511627776)
def q11EdgeS004G000082E0AtanUp : Rat := ((-244584519 : Rat) / 34359738368)
def q11EdgeS004G000082E0AtanIndex : Nat := 1
theorem q11EdgeS004G000082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082E0AtanArgument = q11EdgeS004G000082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082E0AtanArgument = N3.frac (479345753553444373081) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (479345753553444373081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479345753553444373081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082E0AtanMagnitude = N3.frac (479345753553444373081) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (479345753553444373081 : Int) * 116217470230000000000 = (479345753553444373081 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082E0AtanArgument = q11EdgeS004G000082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082E0AtanMagnitude = q11EdgeS004G000082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G000082E0AtanMagnitude = N3.frac (479345753553444373081) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (479345753553444373081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363128283323444373080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (479345753553444373081 : Int) = (116217470230000000000 : Int) * 1 * (479345753553444373081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082E0AtanMagnitude) = N3.frac (116217470230000000000) (479345753553444373081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082E0AtanReduced = N3.frac (116217470230000000000) (479345753553444373081) := rfl
  have hInt14 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 479345753553444373081 = (116217470230000000000 : Int) * 479345753553444373081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082E0AtanMagnitude) = q11EdgeS004G000082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082E0AtanIndex_exact : atIdx q11EdgeS004G000082E0AtanReduced = q11EdgeS004G000082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G000082E0AtanReduced = N3.frac (116217470230000000000) (479345753553444373081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (479345753553444373081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479345753553444373080 rfl
  have hInt12 : (1 : Int) * 479345753553444373081 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 450394008286555626919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (479345753553444373081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479345753553444373080 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (116217470230000000000 : Int) * 8 < (3 : Int) * 479345753553444373081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508297498820333119242 rfl
  have hBridge25 : q11EdgeS004G000082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G000082E0AtanIndex]
theorem q11EdgeS004G000082E0AtanRatio_exact : (q11EdgeS004G000082E0AtanReduced - (q11EdgeS004G000082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082E0AtanReduced * ((q11EdgeS004G000082E0AtanIndex : Rat) / 4)) = q11EdgeS004G000082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G000082E0AtanReduced = N3.frac (116217470230000000000) (479345753553444373081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G000082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G000082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1917383014213777492324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 4 - (1 : Int) * 479345753553444373081) * (1917383014213777492324 : Int) = (-14475872633444373081 : Int) * 479345753553444373081 * 4 := rfl
  have hBridge16 : (q11EdgeS004G000082E0AtanReduced - ((q11EdgeS004G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14475872633444373081) (1917383014213777492324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (1 : Int) * (479345753553444373081 : Int) = (29054367557500000000 : Int) * 479345753553444373081 * 4 := rfl
  have hBridge22 : (q11EdgeS004G000082E0AtanReduced * ((q11EdgeS004G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (29054367557500000000) (479345753553444373081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 479345753553444373081 + (29054367557500000000 : Int) * 1) * (479345753553444373081 : Int) = (508400121110944373081 : Int) * 1 * 479345753553444373081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082E0AtanReduced * ((q11EdgeS004G000082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (508400121110944373081) (479345753553444373081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917383014213777492324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (479345753553444373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2033600484443777492324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (508400121110944373081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-14475872633444373081 : Int) * 479345753553444373081 * (2033600484443777492324 : Int) = (-14475872633444373081 : Int) * 1917383014213777492324 * (508400121110944373081 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082E0AtanReduced - ((q11EdgeS004G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082E0AtanReduced * ((q11EdgeS004G000082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-14475872633444373081) (2033600484443777492324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082E0AtanRatio = N3.frac (-14475872633444373081) (2033600484443777492324) := rfl
  have hInt35 : (2033600484443777492324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2033600484443777492324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-14475872633444373081 : Int) * 2033600484443777492324 = (-14475872633444373081 : Int) * 2033600484443777492324 := rfl
  have hBridge38 : ((q11EdgeS004G000082E0AtanReduced - ((q11EdgeS004G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082E0AtanReduced * ((q11EdgeS004G000082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082E0AtanDown_exact : rdn q11EdgeS004G000082E0AtanRatio = q11EdgeS004G000082E0AtanDown := by
  have hBridge1 : q11EdgeS004G000082E0AtanRatio = N3.frac (-14475872633444373081) (2033600484443777492324) := rfl
  have hInt2 : 0 < (2033600484443777492324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-7826704609 : Int) * 2033600484443777492324 ≤ (-14475872633444373081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1784271676704566623460 rfl
  have hInt4 : (-14475872633444373081 : Int) * 1099511627776 < ((-7826704609 : Int)+1) * 2033600484443777492324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249328807739210868863 rfl
  have hBridge5 : (rdn q11EdgeS004G000082E0AtanRatio) = N3.frac (-7826704609) 1099511627776 := root129_rdn_cert (-7826704609 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-7826704609 : Int) * 1099511627776 = (-7826704609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082E0AtanRatio) = q11EdgeS004G000082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082E0AtanUp_exact : rup q11EdgeS004G000082E0AtanRatio = q11EdgeS004G000082E0AtanUp := by
  have hBridge1 : q11EdgeS004G000082E0AtanRatio = N3.frac (-14475872633444373081) (2033600484443777492324) := rfl
  have hInt2 : 0 < (2033600484443777492324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-7826704608 : Int)-1) * 2033600484443777492324 < (-14475872633444373081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1784271676704566623459 rfl
  have hInt4 : (-14475872633444373081 : Int) * 1099511627776 ≤ (-7826704608 : Int) * 2033600484443777492324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249328807739210868864 rfl
  have hBridge5 : (rup q11EdgeS004G000082E0AtanRatio) = N3.frac (-7826704608) 1099511627776 := root129_rup_cert (-7826704608 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082E0AtanUp = N3.frac (-244584519) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-7826704608 : Int) * 34359738368 = (-244584519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082E0AtanRatio) = q11EdgeS004G000082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082E0AtanH0 : Rat := ((8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G000082E0AtanH1 : Rat := ((2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G000082E0AtanH2 : Rat := ((1224380701450331712523473765774650917216465465336864797205675307047913055493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G000082E0AtanH3 : Rat := ((144682960055761407661744434900033484360467426059455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082E0AtanH4 : Rat := ((13297632700015592045182007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082E0AtanP1 : Rat := ((61257305036541842881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082E0AtanP2 : Rat := ((3752457420339934630582297691139690380161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082E0AtanP3 : Rat := ((229865428834398288817346602147488910992683957799830421483841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082E0AtanP4 : Rat := ((14080936691464236853802559336601122047789450945735792003524838418811524702385921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082E0AtanP5 : Rat := ((862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082E0AtanP6 : Rat := ((52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082E0AtanH6_exact : hsum (-q11EdgeS004G000082E0AtanDown ^ 2) 6 0 = q11EdgeS004G000082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge8 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (-61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082E0AtanH5_exact : hsum (-q11EdgeS004G000082E0AtanDown ^ 2) 5 1 = q11EdgeS004G000082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge8 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (-61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-61257305036541842881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH6)) = q11EdgeS004G000082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E0AtanDown ^ 2) 5 0 q11EdgeS004G000082E0AtanH6 q11EdgeS004G000082E0AtanH5 q11EdgeS004G000082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f594b0c987f3cca2 : q11EdgeS004G000082E0AtanH4 = N3.frac (13297632700015592045182007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanH4_exact : hsum (-q11EdgeS004G000082E0AtanDown ^ 2) 4 2 = q11EdgeS004G000082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge8 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (-61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E0AtanH4 = N3.frac (13297632700015592045182007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f594b0c987f3cca2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-61257305036541842881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-61257305036541842881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH5) = N3.frac (-61257305036541842881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-61257305036541842881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297632700015592045182007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH5)) = N3.frac (13297632700015592045182007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297632700015592045182007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297632700015592045182007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH5)) = q11EdgeS004G000082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E0AtanDown ^ 2) 4 1 q11EdgeS004G000082E0AtanH5 q11EdgeS004G000082E0AtanH4 q11EdgeS004G000082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_68a51dcf2bcb011a : q11EdgeS004G000082E0AtanH3 = N3.frac (144682960055761407661744434900033484360467426059455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanH3_exact : hsum (-q11EdgeS004G000082E0AtanDown ^ 2) 3 3 = q11EdgeS004G000082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge8 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (-61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E0AtanH3 = N3.frac (144682960055761407661744434900033484360467426059455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68a51dcf2bcb011a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E0AtanH4 = N3.frac (13297632700015592045182007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f594b0c987f3cca2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-61257305036541842881 : Int) * (13297632700015592045182007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-814577142568748631480505554076369352842242167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH4) = N3.frac (-814577142568748631480505554076369352842242167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-814577142568748631480505554076369352842242167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144682960055761407661744434900033484360467426059455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH4)) = N3.frac (144682960055761407661744434900033484360467426059455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144682960055761407661744434900033484360467426059455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144682960055761407661744434900033484360467426059455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH4)) = q11EdgeS004G000082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E0AtanDown ^ 2) 3 2 q11EdgeS004G000082E0AtanH4 q11EdgeS004G000082E0AtanH3 q11EdgeS004G000082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6eb85bfa7093cb2c : q11EdgeS004G000082E0AtanH2 = N3.frac (1224380701450331712523473765774650917216465465336864797205675307047913055493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanH2_exact : hsum (-q11EdgeS004G000082E0AtanDown ^ 2) 2 4 = q11EdgeS004G000082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge8 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (-61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E0AtanH2 = N3.frac (1224380701450331712523473765774650917216465465336864797205675307047913055493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6eb85bfa7093cb2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E0AtanH3 = N3.frac (144682960055761407661744434900033484360467426059455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68a51dcf2bcb011a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-61257305036541842881 : Int) * (144682960055761407661744434900033484360467426059455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-8862888217725575550280448038322850396175039587828154519558089574489855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH3) = N3.frac (-8862888217725575550280448038322850396175039587828154519558089574489855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-8862888217725575550280448038322850396175039587828154519558089574489855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224380701450331712523473765774650917216465465336864797205675307047913055493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH3)) = N3.frac (1224380701450331712523473765774650917216465465336864797205675307047913055493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224380701450331712523473765774650917216465465336864797205675307047913055493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224380701450331712523473765774650917216465465336864797205675307047913055493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH3)) = q11EdgeS004G000082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E0AtanDown ^ 2) 2 3 q11EdgeS004G000082E0AtanH3 q11EdgeS004G000082E0AtanH2 q11EdgeS004G000082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b446e114ef7c2a03 : q11EdgeS004G000082E0AtanH1 = N3.frac (2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanH1_exact : hsum (-q11EdgeS004G000082E0AtanDown ^ 2) 1 5 = q11EdgeS004G000082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge8 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (-61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E0AtanH1 = N3.frac (2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b446e114ef7c2a03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E0AtanH2 = N3.frac (1224380701450331712523473765774650917216465465336864797205675307047913055493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6eb85bfa7093cb2c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-61257305036541842881 : Int) * (1224380701450331712523473765774650917216465465336864797205675307047913055493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-75002262109598039284149342393920790877721465101653873526693465171432374565462897177773839995333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH2) = N3.frac (-75002262109598039284149342393920790877721465101653873526693465171432374565462897177773839995333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-75002262109598039284149342393920790877721465101653873526693465171432374565462897177773839995333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH2)) = N3.frac (2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH2)) = q11EdgeS004G000082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E0AtanDown ^ 2) 1 4 q11EdgeS004G000082E0AtanH2 q11EdgeS004G000082E0AtanH1 q11EdgeS004G000082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2fa6937cd657cb25 : q11EdgeS004G000082E0AtanH0 = N3.frac (8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanH0_exact : hsum (-q11EdgeS004G000082E0AtanDown ^ 2) 0 6 = q11EdgeS004G000082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge8 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (-61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082E0AtanH0 = N3.frac (8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fa6937cd657cb25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082E0AtanH1 = N3.frac (2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b446e114ef7c2a03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-61257305036541842881 : Int) * (2466990024226541547126965921283438771575246001856832295415306363569492350902074372379343436571749947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-151121160436151006501809089929797845932991008244060830522881323577049983414411246773119936926286494876256310846494077307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH1) = N3.frac (-151121160436151006501809089929797845932991008244060830522881323577049983414411246773119936926286494876256310846494077307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-151121160436151006501809089929797845932991008244060830522881323577049983414411246773119936926286494876256310846494077307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH1)) = N3.frac (8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082E0AtanDown ^ 2)) * q11EdgeS004G000082E0AtanH1)) = q11EdgeS004G000082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082E0AtanDown ^ 2) 0 5 q11EdgeS004G000082E0AtanH1 q11EdgeS004G000082E0AtanH0 q11EdgeS004G000082E0AtanH1_exact hBridge33
theorem q11EdgeS004G000082E0AtanP0_exact : (q11EdgeS004G000082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce2697b055e37eec : q11EdgeS004G000082E0AtanP1 = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanP1_exact : (q11EdgeS004G000082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G000082E0AtanP1 = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce2697b055e37eec
  have hBridge2 : q11EdgeS004G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge10 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (61257305036541842881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E0AtanP0 * (q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61257305036541842881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (61257305036541842881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E0AtanP0 * (q11EdgeS004G000082E0AtanDown ^ 2)) = q11EdgeS004G000082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0AtanDown ^ 2) 0 q11EdgeS004G000082E0AtanP0 q11EdgeS004G000082E0AtanP1 q11EdgeS004G000082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b23adeaab1cc3cb : q11EdgeS004G000082E0AtanP2 = N3.frac (3752457420339934630582297691139690380161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanP2_exact : (q11EdgeS004G000082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G000082E0AtanP2 = N3.frac (3752457420339934630582297691139690380161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b23adeaab1cc3cb
  have hBridge2 : q11EdgeS004G000082E0AtanP1 = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce2697b055e37eec
  have hBridge3 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge10 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61257305036541842881 : Int) * (61257305036541842881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3752457420339934630582297691139690380161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E0AtanP1 * (q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (3752457420339934630582297691139690380161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3752457420339934630582297691139690380161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3752457420339934630582297691139690380161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E0AtanP1 * (q11EdgeS004G000082E0AtanDown ^ 2)) = q11EdgeS004G000082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0AtanDown ^ 2) 1 q11EdgeS004G000082E0AtanP1 q11EdgeS004G000082E0AtanP2 q11EdgeS004G000082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1736ed492d32d4b9 : q11EdgeS004G000082E0AtanP3 = N3.frac (229865428834398288817346602147488910992683957799830421483841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanP3_exact : (q11EdgeS004G000082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G000082E0AtanP3 = N3.frac (229865428834398288817346602147488910992683957799830421483841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1736ed492d32d4b9
  have hBridge2 : q11EdgeS004G000082E0AtanP2 = N3.frac (3752457420339934630582297691139690380161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b23adeaab1cc3cb
  have hBridge3 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge10 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3752457420339934630582297691139690380161 : Int) * (61257305036541842881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (229865428834398288817346602147488910992683957799830421483841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E0AtanP2 * (q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (229865428834398288817346602147488910992683957799830421483841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229865428834398288817346602147488910992683957799830421483841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (229865428834398288817346602147488910992683957799830421483841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E0AtanP2 * (q11EdgeS004G000082E0AtanDown ^ 2)) = q11EdgeS004G000082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0AtanDown ^ 2) 2 q11EdgeS004G000082E0AtanP2 q11EdgeS004G000082E0AtanP3 q11EdgeS004G000082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66344b3b01c744f9 : q11EdgeS004G000082E0AtanP4 = N3.frac (14080936691464236853802559336601122047789450945735792003524838418811524702385921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanP4_exact : (q11EdgeS004G000082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G000082E0AtanP4 = N3.frac (14080936691464236853802559336601122047789450945735792003524838418811524702385921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66344b3b01c744f9
  have hBridge2 : q11EdgeS004G000082E0AtanP3 = N3.frac (229865428834398288817346602147488910992683957799830421483841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1736ed492d32d4b9
  have hBridge3 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge10 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229865428834398288817346602147488910992683957799830421483841 : Int) * (61257305036541842881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14080936691464236853802559336601122047789450945735792003524838418811524702385921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E0AtanP3 * (q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (14080936691464236853802559336601122047789450945735792003524838418811524702385921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14080936691464236853802559336601122047789450945735792003524838418811524702385921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14080936691464236853802559336601122047789450945735792003524838418811524702385921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E0AtanP3 * (q11EdgeS004G000082E0AtanDown ^ 2)) = q11EdgeS004G000082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0AtanDown ^ 2) 3 q11EdgeS004G000082E0AtanP3 q11EdgeS004G000082E0AtanP4 q11EdgeS004G000082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98cc9d4de1dc547f : q11EdgeS004G000082E0AtanP5 = N3.frac (862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanP5_exact : (q11EdgeS004G000082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G000082E0AtanP5 = N3.frac (862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98cc9d4de1dc547f
  have hBridge2 : q11EdgeS004G000082E0AtanP4 = N3.frac (14080936691464236853802559336601122047789450945735792003524838418811524702385921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66344b3b01c744f9
  have hBridge3 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge10 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14080936691464236853802559336601122047789450945735792003524838418811524702385921 : Int) * (61257305036541842881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E0AtanP4 * (q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E0AtanP4 * (q11EdgeS004G000082E0AtanDown ^ 2)) = q11EdgeS004G000082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0AtanDown ^ 2) 4 q11EdgeS004G000082E0AtanP4 q11EdgeS004G000082E0AtanP5 q11EdgeS004G000082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5f0630c7ae0eb09c : q11EdgeS004G000082E0AtanP6 = N3.frac (52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanP6_exact : (q11EdgeS004G000082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G000082E0AtanP6 = N3.frac (52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f0630c7ae0eb09c
  have hBridge2 : q11EdgeS004G000082E0AtanP5 = N3.frac (862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98cc9d4de1dc547f
  have hBridge3 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7826704609 : Int) * (-7826704609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (61257305036541842881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082E0AtanDown ^ 2) = (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanDown) := pow_two q11EdgeS004G000082E0AtanDown
  have hBridge10 : (q11EdgeS004G000082E0AtanDown ^ 2) = N3.frac (61257305036541842881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (862560234109259029742417904004995487297420766804102950004816270427756149890211800829541611008478401 : Int) * (61257305036541842881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082E0AtanP5 * (q11EdgeS004G000082E0AtanDown ^ 2)) = N3.frac (52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082E0AtanP5 * (q11EdgeS004G000082E0AtanDown ^ 2)) = q11EdgeS004G000082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082E0AtanDown ^ 2) 5 q11EdgeS004G000082E0AtanP5 q11EdgeS004G000082E0AtanP6 q11EdgeS004G000082E0AtanP5_exact hBridge19
def q11EdgeS004G000082E0AtanSeries : QI := ⟨((-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921 : Rat) / (45045 * 2 ^ 520)), ((-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G000082E0AtanShifted : QI := ⟨((3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082E0AtanPositive : QI := ⟨((19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082E0AtanValue : QI := ⟨((732789254965 : Rat) / 549755813888), ((366394627483 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_175b1457508f316c : q11EdgeS004G000082E0AtanSeries.lo = N3.frac (-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fb0a30309386ea1 : q11EdgeS004G000082E0AtanSeries.hi = N3.frac (-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanSeries_exact : atser q11EdgeS004G000082E0AtanRatio = q11EdgeS004G000082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082E0AtanRatio q11EdgeS004G000082E0AtanDown q11EdgeS004G000082E0AtanUp q11EdgeS004G000082E0AtanH0 q11EdgeS004G000082E0AtanP6 q11EdgeS004G000082E0AtanSeries
    q11EdgeS004G000082E0AtanDown_exact q11EdgeS004G000082E0AtanUp_exact q11EdgeS004G000082E0AtanH0_exact q11EdgeS004G000082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E0AtanDown = N3.frac (-7826704609) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082E0AtanUp = N3.frac (-244584519) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G000082E0AtanH0 = N3.frac (8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fa6937cd657cb25
  have hBridge7 : q11EdgeS004G000082E0AtanP6 = N3.frac (52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5f0630c7ae0eb09c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7826704609 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7826704608 rfl
  have hBridge11 : q11EdgeS004G000082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7826704609 : Int) * (8947344706410702112151258121900506346706497581145015411127711789089766960304940328144948029178751299430528234574723570470533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-70028224051976394068100286847827376863201496588595043615649291747292514982954596511762037160038799280117654408850622123902656929786597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanH0) = N3.frac (-70028224051976394068100286847827376863201496588595043615649291747292514982954596511762037160038799280117654408850622123902656929786597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G000082E0AtanDown) = N3.frac (7826704609) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7826704609) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7826704609 : Int) * (52838115373221824259154485435272671038193615361389190636946852251780133286693892688684088501462894008692742688224113281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (413548321122469007108512421599271985586370784383357979000971574207049597649601408278675157619363535780313975262774717441340812129 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G000082E0AtanDown) * q11EdgeS004G000082E0AtanP6) = N3.frac (413548321122469007108512421599271985586370784383357979000971574207049597649601408278675157619363535780313975262774717441340812129) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (413548321122469007108512421599271985586370784383357979000971574207049597649601408278675157619363535780313975262774717441340812129 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (413548321122469007108512421599271985586370784383357979000971574207049597649601408278675157619363535780313975262774717441340812129 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G000082E0AtanDown) * q11EdgeS004G000082E0AtanP6) / (13 : Rat)) = N3.frac (413548321122469007108512421599271985586370784383357979000971574207049597649601408278675157619363535780313975262774717441340812129) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-70028224051976394068100286847827376863201496588595043615649291747292514982954596511762037160038799280117654408850622123902656929786597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (413548321122469007108512421599271985586370784383357979000971574207049597649601408278675157619363535780313975262774717441340812129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanH0) - (((-q11EdgeS004G000082E0AtanDown) * q11EdgeS004G000082E0AtanP6) / (13 : Rat))) = N3.frac (-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-70028224051976394068100286847827376863201496588595043615649291747292514982954596511762037160038799280117654408850622123902656929786597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (413548321122469007108512421599271985586370784383357979000971574207049597649601408278675157619363535780313975262774717441340812129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1100566066056501854194454111160580381049636555812991761127868810022043798668486842023784134484778412830324393077148548189640207095673674252988395081342238972951 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanH0) + (((-q11EdgeS004G000082E0AtanDown) * q11EdgeS004G000082E0AtanP6) / (13 : Rat))) = N3.frac (-1100566066056501854194454111160580381049636555812991761127868810022043798668486842023784134484778412830324393077148548189640207095673674252988395081342238972951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-244584519 : Int) * 1099511627776 - (-7826704609 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G000082E0AtanUp - q11EdgeS004G000082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1100566066056501854194454111160580381049636555812991761127868810022043798668486842023784134484778412830324393077148548189640207095673674252988395081342238972951 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanH0) + (((-q11EdgeS004G000082E0AtanDown) * q11EdgeS004G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G000082E0AtanUp - q11EdgeS004G000082E0AtanDown)) = N3.frac (-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G000082E0AtanSeries.lo = N3.frac (-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_175b1457508f316c
  have hBridge53 : q11EdgeS004G000082E0AtanSeries.hi = N3.frac (-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fb0a30309386ea1
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanH0) - (((-q11EdgeS004G000082E0AtanDown) * q11EdgeS004G000082E0AtanP6) / (13 : Rat))) = q11EdgeS004G000082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G000082E0AtanDown * q11EdgeS004G000082E0AtanH0) + (((-q11EdgeS004G000082E0AtanDown) * q11EdgeS004G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G000082E0AtanUp - q11EdgeS004G000082E0AtanDown)) = q11EdgeS004G000082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9f87fc3fc5e63c2e : q11EdgeS004G000082E0AtanShifted.lo = N3.frac (3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa542f8ce0aad5ab : q11EdgeS004G000082E0AtanShifted.hi = N3.frac (3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanShifted_exact : atanS q11EdgeS004G000082E0AtanReduced = q11EdgeS004G000082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082E0AtanReduced q11EdgeS004G000082E0AtanRatio q11EdgeS004G000082E0AtanIndex q11EdgeS004G000082E0AtanSeries q11EdgeS004G000082E0AtanShifted
    q11EdgeS004G000082E0AtanIndex_exact q11EdgeS004G000082E0AtanRatio_exact q11EdgeS004G000082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082E0AtanSeries.lo = N3.frac (-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_175b1457508f316c
  have hBridge9 : q11EdgeS004G000082E0AtanSeries.hi = N3.frac (-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fb0a30309386ea1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1100566066056501854194454114026470246428346775074982842810823670135593334445157636500517143739632124542062152448367390491829510053249522824017186949834067026921 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G000082E0AtanSeries.lo) = N3.frac (3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1100566065915882690745470241097996333833603379570546157791525184531593073422161972048647792126459224417829397236254144077276445767348220188514854269720397995031 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G000082E0AtanSeries.hi) = N3.frac (3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082E0AtanShifted.lo = N3.frac (3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f87fc3fc5e63c2e
  have hBridge21 : q11EdgeS004G000082E0AtanShifted.hi = N3.frac (3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa542f8ce0aad5ab
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G000082E0AtanSeries.lo) = q11EdgeS004G000082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G000082E0AtanSeries.hi) = q11EdgeS004G000082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2deb31295cc13eb8 : q11EdgeS004G000082E0AtanPositive.lo = N3.frac (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb9afcefcd7d23c7 : q11EdgeS004G000082E0AtanPositive.hi = N3.frac (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082E0AtanPositive_exact : atanP q11EdgeS004G000082E0AtanMagnitude = q11EdgeS004G000082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082E0AtanMagnitude q11EdgeS004G000082E0AtanReduced q11EdgeS004G000082E0AtanShifted q11EdgeS004G000082E0AtanPositive
    q11EdgeS004G000082E0AtanReduced_exact q11EdgeS004G000082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E0AtanMagnitude = N3.frac (479345753553444373081) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (479345753553444373081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363128283323444373080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082E0AtanShifted.lo = N3.frac (3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f87fc3fc5e63c2e
  have hBridge24 : q11EdgeS004G000082E0AtanShifted.hi = N3.frac (3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa542f8ce0aad5ab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3507249287355275444916090004958925045800766019265133309805266560671038500444015783594952257142028111470008799624025334672063760420018671741666660192034227913397420769549723033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082E0AtanShifted.hi) = N3.frac (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3507249287341864956429017185866264406304334371296930905545470399143504449198405615999004787019755589784208871509543554920905487044266169501887713064733879130626558466352503399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082E0AtanShifted.lo) = N3.frac (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082E0AtanPositive.lo = N3.frac (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2deb31295cc13eb8
  have hBridge46 : q11EdgeS004G000082E0AtanPositive.hi = N3.frac (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb9afcefcd7d23c7
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082E0AtanShifted.hi) = q11EdgeS004G000082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082E0AtanShifted.lo) = q11EdgeS004G000082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082E0AtanValue_exact : atanI q11EdgeS004G000082E0AtanArgument = q11EdgeS004G000082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082E0AtanArgument q11EdgeS004G000082E0AtanMagnitude q11EdgeS004G000082E0AtanPositive q11EdgeS004G000082E0AtanValue
    q11EdgeS004G000082E0AtanMagnitude_exact q11EdgeS004G000082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E0AtanArgument = N3.frac (479345753553444373081) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (479345753553444373081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479345753553444373081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082E0AtanPositive.lo = N3.frac (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2deb31295cc13eb8
  have hBridge10 : q11EdgeS004G000082E0AtanPositive.hi = N3.frac (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb9afcefcd7d23c7
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1465578509930 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8240484080508136290004803794032433256144223156566089312457534984590980627597206947641678261660815118175573351301312092352684933913071816419466833685621571272957197164899991552 rfl
  have hInt13 : (19654123691105221485056878622906473411128666794666793248082515766001578653740685869013653690557859240016668026373827759738165455039713423665437111786580716230087498962596289127 : Int) * 1099511627776 < ((1465578509930 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6504503912760034763469609195327487125015640939834896031769950982998054058307649584830011869221220157710595717351282247508334198197868936589251518840722620727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G000082E0AtanPositive.lo) = N3.frac (1465578509930) 1099511627776 := root129_rdn_cert (1465578509930 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1465578509932 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8240484193994136840626174337639473907510808789604580600889574240539995596768811478837842649217393510326957879665542101069681516696533615552090351552763840413317128443444330495 rfl
  have hInt17 : (19654123691118631973617676381965474905892470507581795254248111248011117631707433466447546334109656044364826405142719715868754573758728897604521154574435768777901953028425229721 : Int) * 1099511627776 ≤ (1465578509932 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6504503799274034212848238651720446473649055306796404743337911727049039089136045053633847481664641765559211188987052238791337615414407137456628000973580351586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G000082E0AtanPositive.hi) = N3.frac (1465578509932) 1099511627776 := root129_rup_cert (1465578509932 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082E0AtanValue.lo = N3.frac (732789254965) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G000082E0AtanValue.hi = N3.frac (366394627483) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465578509930 : Int) * 549755813888 = (732789254965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082E0AtanPositive.lo) = q11EdgeS004G000082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1465578509932 : Int) * 274877906944 = (366394627483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082E0AtanPositive.hi) = q11EdgeS004G000082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082E0 : EV := ⟨⟨((404632584079 : Rat) / 1099511627776), ((404632587519 : Rat) / 1099511627776)⟩, ⟨((923879467633 : Rat) / 1099511627776), ((1847758938319 : Rat) / 2199023255552)⟩, ⟨((732789254965 : Rat) / 549755813888), ((366394627483 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G000082E0AtU_exact : edge q11EdgeS004G000082E0U q11EdgeS004G000082Y = q11EdgeS004G000082E0 := by
  refine q11Edge082_exact q11EdgeS004G000082E0U q11EdgeS004G000082Y q11EdgeS004G000082E0LogArgument q11EdgeS004G000082E0AtanArgument q11EdgeS004G000082E0LogValue q11EdgeS004G000082E0AtanValue q11EdgeS004G000082E0
    q11EdgeS004G000082E0LogArgument_exact q11EdgeS004G000082E0AtanArgument_exact q11EdgeS004G000082E0LogValue_exact q11EdgeS004G000082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082E0U = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge5 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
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
  have hInt17 : 0 < (212877805902500845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212877805902500844999 rfl
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (479345753553444373081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479345753553444373081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082E0LogValue.lo = N3.frac (923879467633) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G000082E0LogValue.hi = N3.frac (1847758938319) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (923879467633 : Int) * (1099511627776 : Int) = (923879467633 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.lo) = N3.frac (923879467633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1847758938319 : Int) * (2199023255552 : Int) = (1847758938319 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.hi) = N3.frac (1847758938319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082E0AtanValue.lo = N3.frac (732789254965) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G000082E0AtanValue.hi = N3.frac (366394627483) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((923879467633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-175632160143 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.lo) - (1 : Rat)) = N3.frac (-175632160143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (479345753553444373081 : Int) * (-175632160143 : Int) * (234061622885242084835165470720000 : Int) = (-84188530151965553442204430310583 : Int) * 212877805902500845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.lo) - (1 : Rat))) = N3.frac (-84188530151965553442204430310583) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (732789254965 : Int) * (182860642879095378777473024 : Int) = (133067052224623073737421875 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082E0AtanValue.lo) = N3.frac (133067052224623073737421875) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-84188530151965553442204430310583 : Int) * 182860642879095378777473024 + (133067052224623073737421875 : Int) * 234061622885242084835165470720000) * (234061622885242084835165470720000 : Int) = (86137296695551980941695569689417 : Int) * 234061622885242084835165470720000 * 182860642879095378777473024 := rfl
  have hBridge57 : ((q11EdgeS004G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E0AtanValue.lo)) = N3.frac (86137296695551980941695569689417) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1847758938319 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-351264317233 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.hi) - (1 : Rat)) = N3.frac (-351264317233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (479345753553444373081 : Int) * (-351264317233 : Int) * (468123245770484169670330941440000 : Int) = (-168377058840488521285743189604873 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.hi) - (1 : Rat))) = N3.frac (-168377058840488521285743189604873) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (366394627483 : Int) * (91430321439547689388736512 : Int) = (66533526112402331767328125 : Int) * 42575561180500169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082E0AtanValue.hi) = N3.frac (66533526112402331767328125) (91430321439547689388736512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-168377058840488521285743189604873 : Int) * 91430321439547689388736512 + (66533526112402331767328125 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (172274594855011417362976810395127 : Int) * 468123245770484169670330941440000 * 91430321439547689388736512 := rfl
  have hBridge77 : ((q11EdgeS004G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E0AtanValue.hi)) = N3.frac (172274594855011417362976810395127) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234061622885242084835165470720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (404632584079 : Int) * 234061622885242084835165470720000 ≤ (86137296695551980941695569689417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170716003690681991670519763566592 rfl
  have hInt80 : (86137296695551980941695569689417 : Int) * 1099511627776 < ((404632584079 : Int)+1) * 234061622885242084835165470720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63345619194560093164645707153407 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E0AtanValue.lo))) = N3.frac (404632584079) 1099511627776 := root129_rdn_cert (404632584079 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((404632587519 : Int)-1) * 468123245770484169670330941440000 < (172274594855011417362976810395127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48859090467796364242472562327551 rfl
  have hInt84 : (172274594855011417362976810395127 : Int) * 1099511627776 ≤ (404632587519 : Int) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419264155302687805427858379112448 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E0AtanValue.hi))) = N3.frac (404632587519) 1099511627776 := root129_rup_cert (404632587519 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082E0.g.lo = N3.frac (404632584079) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (404632584079 : Int) * 1099511627776 = (404632584079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E0AtanValue.lo))) = q11EdgeS004G000082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082E0.g.hi = N3.frac (404632587519) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (404632587519 : Int) * 1099511627776 = (404632587519 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082E0AtanValue.hi))) = q11EdgeS004G000082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082E0.l.lo = N3.frac (923879467633) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (923879467633 : Int) * 1099511627776 = (923879467633 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.lo) = q11EdgeS004G000082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082E0.l.hi = N3.frac (1847758938319) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1847758938319 : Int) * 2199023255552 = (1847758938319 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082E0LogValue.hi) = q11EdgeS004G000082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082E0.a.lo = N3.frac (732789254965) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (732789254965 : Int) * 549755813888 = (732789254965 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G000082E0AtanValue.lo = q11EdgeS004G000082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082E0.a.hi = N3.frac (366394627483) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (366394627483 : Int) * 274877906944 = (366394627483 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G000082E0AtanValue.hi = q11EdgeS004G000082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082E0_exact : edge (q11EdgeS004G000082X) q11EdgeS004G000082Y = q11EdgeS004G000082E0 := by
  rw [q11EdgeS004G000082E0U_exact]
  exact q11EdgeS004G000082E0AtU_exact

end Li2Lean.P0.Q11Data
end
