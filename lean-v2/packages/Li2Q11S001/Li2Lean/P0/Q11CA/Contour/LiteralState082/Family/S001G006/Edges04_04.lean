/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082P04U : Rat := ((8276269887359430386011 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082P04LogArgument : Rat := ((68663546623764684221182940903902016464492121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082P04AtanArgument : Rat := ((8276269887359430386011 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082P04U_exact : q11EdgeS001G006082X - pinnedEdge 4 = q11EdgeS001G006082P04U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (24 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (8276269887359430386011 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 4) = N3.frac (8276269887359430386011) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P04U = N3.frac (8276269887359430386011) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8276269887359430386011 : Int) * 5006365377294567445000 = (8276269887359430386011 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 4) = q11EdgeS001G006082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P04LogArgument_exact : q11EdgeS001G006082P04U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P04LogArgument := by
  have hBridge1 : q11EdgeS001G006082P04U = N3.frac (8276269887359430386011) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8276269887359430386011 : Int) * (8276269887359430386011 : Int) * (25063694290973776644765473509653828025000000 : Int) = (68496643248412478529560440903902016464492121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082P04U * q11EdgeS001G006082P04U) = N3.frac (68496643248412478529560440903902016464492121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04U ^ 2) = (q11EdgeS001G006082P04U * q11EdgeS001G006082P04U) := pow_two q11EdgeS001G006082P04U
  have hBridge8 : (q11EdgeS001G006082P04U ^ 2) = N3.frac (68496643248412478529560440903902016464492121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68496643248412478529560440903902016464492121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (68663546623764684221182940903902016464492121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P04U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (68663546623764684221182940903902016464492121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P04LogArgument = N3.frac (68663546623764684221182940903902016464492121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68663546623764684221182940903902016464492121 : Int) * 25063694290973776644765473509653828025000000 = (68663546623764684221182940903902016464492121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082P04U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P04AtanArgument_exact : q11EdgeS001G006082P04U / q11EdgeS001G006082Y = q11EdgeS001G006082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P04U = N3.frac (8276269887359430386011) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8276269887359430386011 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (8276269887359430386011 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P04U / q11EdgeS001G006082Y) = N3.frac (8276269887359430386011) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P04AtanArgument = N3.frac (8276269887359430386011) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8276269887359430386011 : Int) * 408538095350000000000 = (8276269887359430386011 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P04U / q11EdgeS001G006082Y) = q11EdgeS001G006082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P04LogK : Int := 2
def q11EdgeS001G006082P04LogDown : Rat := ((376522546121 : Rat) / 549755813888)
def q11EdgeS001G006082P04LogUp : Rat := ((753045092243 : Rat) / 1099511627776)
def q11EdgeS001G006082P04LogY : Rat := ((-173233267767 : Rat) / 926278360009)
theorem q11EdgeS001G006082P04LogK_exact : logRed q11EdgeS001G006082P04LogArgument = q11EdgeS001G006082P04LogK := by
  have hBridge1 : q11EdgeS001G006082P04LogArgument = N3.frac (68663546623764684221182940903902016464492121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11705634855903562528887984589139489413634281 : Int) * 68663546623764684221182940903902016464492121 + (-32068313448052030644784998986806383748731580 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P04LogArgument.num = (68663546623764684221182940903902016464492121 : Int) ∧ q11EdgeS001G006082P04LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (11705634855903562528887984589139489413634281) (-32068313448052030644784998986806383748731580) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68663546623764684221182940903902016464492121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68663546623764684221182940903902016464492121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68663546623764684221182940903902016464492121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50127388581947553289530947019307656050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68663546623764684221182940903902016464492121 : Int) * 1 * (50127388581947553289530947019307656050000000 : Int) = (68663546623764684221182940903902016464492121 : Int) * 25063694290973776644765473509653828025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P04LogArgument / pow2z (1 : Int)) = N3.frac (68663546623764684221182940903902016464492121) (50127388581947553289530947019307656050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50127388581947553289530947019307656050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50127388581947553289530947019307656049999999 rfl
  have hInt41 : (4 : Int) * 50127388581947553289530947019307656050000000 < (68663546623764684221182940903902016464492121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5481085543503839505425034634475425193476362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G006082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68663546623764684221182940903902016464492121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G006082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G006082P04LogDown_exact : rdn (q11EdgeS001G006082P04LogArgument / pow2z q11EdgeS001G006082P04LogK) = q11EdgeS001G006082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogArgument = N3.frac (68663546623764684221182940903902016464492121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100254777163895106579061894038615312100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68663546623764684221182940903902016464492121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (68663546623764684221182940903902016464492121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P04LogArgument / pow2z q11EdgeS001G006082P04LogK) = N3.frac (68663546623764684221182940903902016464492121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100254777163895106579061894038615312100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753045092242 : Int) * 100254777163895106579061894038615312100000000 ≤ (68663546623764684221182940903902016464492121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82231307373393111395821302584365737636752896 rfl
  have hInt18 : (68663546623764684221182940903902016464492121 : Int) * 1099511627776 < ((753045092242 : Int)+1) * 100254777163895106579061894038615312100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18023469790501995183240591454249574463247103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P04LogArgument / pow2z q11EdgeS001G006082P04LogK)) = N3.frac (753045092242) 1099511627776 := root129_rdn_cert (753045092242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P04LogDown = N3.frac (376522546121) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753045092242 : Int) * 549755813888 = (376522546121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P04LogArgument / pow2z q11EdgeS001G006082P04LogK)) = q11EdgeS001G006082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P04LogUp_exact : rup (q11EdgeS001G006082P04LogArgument / pow2z q11EdgeS001G006082P04LogK) = q11EdgeS001G006082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G006082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogArgument = N3.frac (68663546623764684221182940903902016464492121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100254777163895106579061894038615312100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68663546623764684221182940903902016464492121 : Int) * 1 * (100254777163895106579061894038615312100000000 : Int) = (68663546623764684221182940903902016464492121 : Int) * 25063694290973776644765473509653828025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P04LogArgument / pow2z q11EdgeS001G006082P04LogK) = N3.frac (68663546623764684221182940903902016464492121) (100254777163895106579061894038615312100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100254777163895106579061894038615312100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753045092243 : Int)-1) * 100254777163895106579061894038615312100000000 < (68663546623764684221182940903902016464492121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82231307373393111395821302584365737636752895 rfl
  have hInt18 : (68663546623764684221182940903902016464492121 : Int) * 1099511627776 ≤ (753045092243 : Int) * 100254777163895106579061894038615312100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18023469790501995183240591454249574463247104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P04LogArgument / pow2z q11EdgeS001G006082P04LogK)) = N3.frac (753045092243) 1099511627776 := root129_rup_cert (753045092243 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P04LogUp = N3.frac (753045092243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753045092243 : Int) * 1099511627776 = (753045092243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P04LogArgument / pow2z q11EdgeS001G006082P04LogK)) = q11EdgeS001G006082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P04LogY_exact : logCoordinate q11EdgeS001G006082P04LogDown = q11EdgeS001G006082P04LogY := by
  have hBridge1 : q11EdgeS001G006082P04LogDown = N3.frac (376522546121) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376522546121 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173233267767 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P04LogDown - (1 : Rat)) = N3.frac (-173233267767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376522546121 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926278360009 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P04LogDown + (1 : Rat)) = N3.frac (926278360009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173233267767 : Int) * 549755813888 * (926278360009 : Int) = (-173233267767 : Int) * 549755813888 * (926278360009 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P04LogDown - (1 : Rat)) / (q11EdgeS001G006082P04LogDown + (1 : Rat))) = N3.frac (-173233267767) (926278360009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P04LogDown = ((q11EdgeS001G006082P04LogDown - (1 : Rat)) / (q11EdgeS001G006082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P04LogDown = N3.frac (-173233267767) (926278360009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt23 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173233267767 : Int) * 926278360009 = (-173233267767 : Int) * 926278360009 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P04LogDown = q11EdgeS001G006082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P04LogH0 : Rat := ((25877344376704347345421008668942460000117905489749968697676176552602096647805798238313105689917580430488793947633313122516 : Rat) / 25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055)
def q11EdgeS001G006082P04LogH1 : Rat := ((30446953653972656306844110318171412104604225275487399607989426459876241055294642063284400613612247 : Rat) / 89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965)
def q11EdgeS001G006082P04LogH2 : Rat := ((7126146388221228682092701741989176648911071249676884457548768699810326176 : Rat) / 34738558873524299743535512843190981399671144274791395371439871710310429255)
def q11EdgeS001G006082P04LogH3 : Rat := ((8324239073954663987112713574575147984807304051095 : Rat) / 56683518125829065814480630251941644136543928025197)
def q11EdgeS001G006082P04LogH4 : Rat := ((9707995487981686805777492 : Rat) / 84941168421875298437528019)
def q11EdgeS001G006082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P04LogP1 : Rat := ((30009765061233121166289 : Rat) / 857991600220962610480081)
def q11EdgeS001G006082P04LogP2 : Rat := ((900585999030408156583212751935429943590031521 : Rat) / 736149586049728127460787405869372001773297766561)
def q11EdgeS001G006082P04LogP3 : Rat := ((27026374248338468232437828154799902739171133517264849408849792595569 : Rat) / 631610161336805449882463869876199661812202623178025370389815849278371441)
def q11EdgeS001G006082P04LogP4 : Rat := ((811055141649598321149406821649405903509305192886160058483833930443098095462603801773573441 : Rat) / 541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721)
def q11EdgeS001G006082P04LogP5 : Rat := ((24339574252609595723259770657204125767824126384751002898071541857978069288726376133115030940093525708265114930449 : Rat) / 464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401)
def q11EdgeS001G006082P04LogP6 : Rat := ((730424905011252703745962154952236485632820351792886687927902792068410144671950253180672086083500941799550647768786613601787897998433761 : Rat) / 398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481)
theorem q11EdgeS001G006082P04LogH6_exact : hsum (q11EdgeS001G006082P04LogY ^ 2) 6 0 = q11EdgeS001G006082P04LogH6 := by
  have hBridge1 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt2 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge6 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge8 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P04LogH5_exact : hsum (q11EdgeS001G006082P04LogY ^ 2) 5 1 = q11EdgeS001G006082P04LogH5 := by
  have hBridge1 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt2 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge6 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge8 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30009765061233121166289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857991600220962610480081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH6)) = q11EdgeS001G006082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 5 0 q11EdgeS001G006082P04LogH6 q11EdgeS001G006082P04LogH5 q11EdgeS001G006082P04LogH6_exact hBridge32
theorem q11EdgeS001G006082P04LogH4_exact : hsum (q11EdgeS001G006082P04LogY ^ 2) 4 2 = q11EdgeS001G006082P04LogH4 := by
  have hBridge1 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt2 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge6 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge8 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogH4 = N3.frac (9707995487981686805777492) (84941168421875298437528019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9437907602430588715280891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30009765061233121166289 : Int) * (1 : Int) * (9437907602430588715280891 : Int) = (30009765061233121166289 : Int) * 857991600220962610480081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH5) = N3.frac (30009765061233121166289) (9437907602430588715280891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9437907602430588715280891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84941168421875298437528019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9437907602430588715280891 + (30009765061233121166289 : Int) * 9) * (84941168421875298437528019 : Int) = (9707995487981686805777492 : Int) * 9 * 9437907602430588715280891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH5)) = N3.frac (9707995487981686805777492) (84941168421875298437528019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84941168421875298437528019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84941168421875298437528019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9707995487981686805777492 : Int) * 84941168421875298437528019 = (9707995487981686805777492 : Int) * 84941168421875298437528019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH5)) = q11EdgeS001G006082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 4 1 q11EdgeS001G006082P04LogH5 q11EdgeS001G006082P04LogH4 q11EdgeS001G006082P04LogH5_exact hBridge32
theorem q11EdgeS001G006082P04LogH3_exact : hsum (q11EdgeS001G006082P04LogY ^ 2) 3 3 = q11EdgeS001G006082P04LogH3 := by
  have hBridge1 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt2 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge6 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge8 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogH3 = N3.frac (8324239073954663987112713574575147984807304051095) (56683518125829065814480630251941644136543928025197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P04LogH4 = N3.frac (9707995487981686805777492) (84941168421875298437528019) := rfl
  have hInt19 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84941168421875298437528019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8097645446547009402068661464563092019506275432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30009765061233121166289 : Int) * (9707995487981686805777492 : Int) * (8097645446547009402068661464563092019506275432171 : Int) = (32370518201093512149150301430293709328718374132 : Int) * 857991600220962610480081 * 84941168421875298437528019 := rfl
  have hBridge23 : ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH4) = N3.frac (32370518201093512149150301430293709328718374132) (8097645446547009402068661464563092019506275432171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8097645446547009402068661464563092019506275432171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56683518125829065814480630251941644136543928025197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8097645446547009402068661464563092019506275432171 + (32370518201093512149150301430293709328718374132 : Int) * 7) * (56683518125829065814480630251941644136543928025197 : Int) = (8324239073954663987112713574575147984807304051095 : Int) * 7 * 8097645446547009402068661464563092019506275432171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH4)) = N3.frac (8324239073954663987112713574575147984807304051095) (56683518125829065814480630251941644136543928025197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56683518125829065814480630251941644136543928025197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56683518125829065814480630251941644136543928025197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8324239073954663987112713574575147984807304051095 : Int) * 56683518125829065814480630251941644136543928025197 = (8324239073954663987112713574575147984807304051095 : Int) * 56683518125829065814480630251941644136543928025197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH4)) = q11EdgeS001G006082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 3 2 q11EdgeS001G006082P04LogH4 q11EdgeS001G006082P04LogH3 q11EdgeS001G006082P04LogH4_exact hBridge32
theorem q11EdgeS001G006082P04LogH2_exact : hsum (q11EdgeS001G006082P04LogY ^ 2) 2 4 = q11EdgeS001G006082P04LogH2 := by
  have hBridge1 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt2 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge6 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge8 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogH2 = N3.frac (7126146388221228682092701741989176648911071249676884457548768699810326176) (34738558873524299743535512843190981399671144274791395371439871710310429255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P04LogH3 = N3.frac (8324239073954663987112713574575147984807304051095) (56683518125829065814480630251941644136543928025197) := rfl
  have hInt19 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56683518125829065814480630251941644136543928025197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6947711774704859948707102568638196279934228854958279074287974342062085851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30009765061233121166289 : Int) * (8324239073954663987112713574575147984807304051095 : Int) * (6947711774704859948707102568638196279934228854958279074287974342062085851 : Int) = (35686922703273746677119834670196073795368478943721076652158871549648065 : Int) * 857991600220962610480081 * 56683518125829065814480630251941644136543928025197 := rfl
  have hBridge23 : ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH3) = N3.frac (35686922703273746677119834670196073795368478943721076652158871549648065) (6947711774704859948707102568638196279934228854958279074287974342062085851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6947711774704859948707102568638196279934228854958279074287974342062085851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34738558873524299743535512843190981399671144274791395371439871710310429255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6947711774704859948707102568638196279934228854958279074287974342062085851 + (35686922703273746677119834670196073795368478943721076652158871549648065 : Int) * 5) * (34738558873524299743535512843190981399671144274791395371439871710310429255 : Int) = (7126146388221228682092701741989176648911071249676884457548768699810326176 : Int) * 5 * 6947711774704859948707102568638196279934228854958279074287974342062085851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH3)) = N3.frac (7126146388221228682092701741989176648911071249676884457548768699810326176) (34738558873524299743535512843190981399671144274791395371439871710310429255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34738558873524299743535512843190981399671144274791395371439871710310429255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34738558873524299743535512843190981399671144274791395371439871710310429255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7126146388221228682092701741989176648911071249676884457548768699810326176 : Int) * 34738558873524299743535512843190981399671144274791395371439871710310429255 = (7126146388221228682092701741989176648911071249676884457548768699810326176 : Int) * 34738558873524299743535512843190981399671144274791395371439871710310429255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH3)) = q11EdgeS001G006082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 2 3 q11EdgeS001G006082P04LogH3 q11EdgeS001G006082P04LogH2 q11EdgeS001G006082P04LogH3_exact hBridge32
theorem q11EdgeS001G006082P04LogH1_exact : hsum (q11EdgeS001G006082P04LogY ^ 2) 1 5 = q11EdgeS001G006082P04LogH1 := by
  have hBridge1 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt2 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge6 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge8 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogH1 = N3.frac (30446953653972656306844110318171412104604225275487399607989426459876241055294642063284400613612247) (89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P04LogH2 = N3.frac (7126146388221228682092701741989176648911071249676884457548768699810326176) (34738558873524299743535512843190981399671144274791395371439871710310429255) := rfl
  have hInt19 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34738558873524299743535512843190981399671144274791395371439871710310429255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29805391717265234228845535573464336127370357069963867702954276373925383085675839408962696737169655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30009765061233121166289 : Int) * (7126146388221228682092701741989176648911071249676884457548768699810326176 : Int) * (29805391717265234228845535573464336127370357069963867702954276373925383085675839408962696737169655 : Int) = (213853978902474025999524914902358659077956068507843968345050028650285989872934218107234625480864 : Int) * 857991600220962610480081 * 34738558873524299743535512843190981399671144274791395371439871710310429255 := rfl
  have hBridge23 : ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH2) = N3.frac (213853978902474025999524914902358659077956068507843968345050028650285989872934218107234625480864) (29805391717265234228845535573464336127370357069963867702954276373925383085675839408962696737169655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29805391717265234228845535573464336127370357069963867702954276373925383085675839408962696737169655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29805391717265234228845535573464336127370357069963867702954276373925383085675839408962696737169655 + (213853978902474025999524914902358659077956068507843968345050028650285989872934218107234625480864 : Int) * 3) * (89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965 : Int) = (30446953653972656306844110318171412104604225275487399607989426459876241055294642063284400613612247 : Int) * 3 * 29805391717265234228845535573464336127370357069963867702954276373925383085675839408962696737169655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH2)) = N3.frac (30446953653972656306844110318171412104604225275487399607989426459876241055294642063284400613612247) (89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30446953653972656306844110318171412104604225275487399607989426459876241055294642063284400613612247 : Int) * 89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965 = (30446953653972656306844110318171412104604225275487399607989426459876241055294642063284400613612247 : Int) * 89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH2)) = q11EdgeS001G006082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 1 4 q11EdgeS001G006082P04LogH2 q11EdgeS001G006082P04LogH1 q11EdgeS001G006082P04LogH2_exact hBridge32
theorem q11EdgeS001G006082P04LogH0_exact : hsum (q11EdgeS001G006082P04LogY ^ 2) 0 6 = q11EdgeS001G006082P04LogH0 := by
  have hBridge1 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt2 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge6 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge8 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P04LogH0 = N3.frac (25877344376704347345421008668942460000117905489749968697676176552602096647805798238313105689917580430488793947633313122516) (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P04LogH1 = N3.frac (30446953653972656306844110318171412104604225275487399607989426459876241055294642063284400613612247) (89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965) := rfl
  have hInt19 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30009765061233121166289 : Int) * (30446953653972656306844110318171412104604225275487399607989426459876241055294642063284400613612247 : Int) * (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 : Int) = (304568641995324244810750970925418962278689018454979417854855033850853744567967154742888249179011142613082553756617980461 : Int) * 857991600220962610480081 * 89416175151795702686536606720393008382111071209891603108862829121776149257027518226888090211508965 := rfl
  have hBridge23 : ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH1) = N3.frac (304568641995324244810750970925418962278689018454979417854855033850853744567967154742888249179011142613082553756617980461) (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 + (304568641995324244810750970925418962278689018454979417854855033850853744567967154742888249179011142613082553756617980461 : Int) * 1) * (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 : Int) = (25877344376704347345421008668942460000117905489749968697676176552602096647805798238313105689917580430488793947633313122516 : Int) * 1 * 25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH1)) = N3.frac (25877344376704347345421008668942460000117905489749968697676176552602096647805798238313105689917580430488793947633313122516) (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25877344376704347345421008668942460000117905489749968697676176552602096647805798238313105689917580430488793947633313122516 : Int) * 25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 = (25877344376704347345421008668942460000117905489749968697676176552602096647805798238313105689917580430488793947633313122516 : Int) * 25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P04LogY ^ 2) * q11EdgeS001G006082P04LogH1)) = q11EdgeS001G006082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 0 5 q11EdgeS001G006082P04LogH1 q11EdgeS001G006082P04LogH0 q11EdgeS001G006082P04LogH1_exact hBridge32
theorem q11EdgeS001G006082P04LogP0_exact : (q11EdgeS001G006082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P04LogP0 := by
  have hBridge1 : q11EdgeS001G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P04LogP1_exact : (q11EdgeS001G006082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P04LogP1 := by
  have hBridge1 : q11EdgeS001G006082P04LogP1 = N3.frac (30009765061233121166289) (857991600220962610480081) := rfl
  have hBridge2 : q11EdgeS001G006082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt4 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge8 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge10 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30009765061233121166289 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 1 * 857991600220962610480081 := rfl
  have hBridge15 : (q11EdgeS001G006082P04LogP0 * (q11EdgeS001G006082P04LogY ^ 2)) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30009765061233121166289 : Int) * 857991600220962610480081 = (30009765061233121166289 : Int) * 857991600220962610480081 := rfl
  have hBridge19 : (q11EdgeS001G006082P04LogP0 * (q11EdgeS001G006082P04LogY ^ 2)) = q11EdgeS001G006082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 0 q11EdgeS001G006082P04LogP0 q11EdgeS001G006082P04LogP1 q11EdgeS001G006082P04LogP0_exact hBridge19
theorem q11EdgeS001G006082P04LogP2_exact : (q11EdgeS001G006082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P04LogP2 := by
  have hBridge1 : q11EdgeS001G006082P04LogP2 = N3.frac (900585999030408156583212751935429943590031521) (736149586049728127460787405869372001773297766561) := rfl
  have hBridge2 : q11EdgeS001G006082P04LogP1 = N3.frac (30009765061233121166289) (857991600220962610480081) := rfl
  have hBridge3 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt4 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge8 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge10 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge9.trans hBridge8
  have hInt11 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736149586049728127460787405869372001773297766561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30009765061233121166289 : Int) * (30009765061233121166289 : Int) * (736149586049728127460787405869372001773297766561 : Int) = (900585999030408156583212751935429943590031521 : Int) * 857991600220962610480081 * 857991600220962610480081 := rfl
  have hBridge15 : (q11EdgeS001G006082P04LogP1 * (q11EdgeS001G006082P04LogY ^ 2)) = N3.frac (900585999030408156583212751935429943590031521) (736149586049728127460787405869372001773297766561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736149586049728127460787405869372001773297766561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736149586049728127460787405869372001773297766561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (900585999030408156583212751935429943590031521 : Int) * 736149586049728127460787405869372001773297766561 = (900585999030408156583212751935429943590031521 : Int) * 736149586049728127460787405869372001773297766561 := rfl
  have hBridge19 : (q11EdgeS001G006082P04LogP1 * (q11EdgeS001G006082P04LogY ^ 2)) = q11EdgeS001G006082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 1 q11EdgeS001G006082P04LogP1 q11EdgeS001G006082P04LogP2 q11EdgeS001G006082P04LogP1_exact hBridge19
theorem q11EdgeS001G006082P04LogP3_exact : (q11EdgeS001G006082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P04LogP3 := by
  have hBridge1 : q11EdgeS001G006082P04LogP3 = N3.frac (27026374248338468232437828154799902739171133517264849408849792595569) (631610161336805449882463869876199661812202623178025370389815849278371441) := rfl
  have hBridge2 : q11EdgeS001G006082P04LogP2 = N3.frac (900585999030408156583212751935429943590031521) (736149586049728127460787405869372001773297766561) := rfl
  have hBridge3 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt4 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge8 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge10 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge9.trans hBridge8
  have hInt11 : (736149586049728127460787405869372001773297766561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (631610161336805449882463869876199661812202623178025370389815849278371441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (900585999030408156583212751935429943590031521 : Int) * (30009765061233121166289 : Int) * (631610161336805449882463869876199661812202623178025370389815849278371441 : Int) = (27026374248338468232437828154799902739171133517264849408849792595569 : Int) * 736149586049728127460787405869372001773297766561 * 857991600220962610480081 := rfl
  have hBridge15 : (q11EdgeS001G006082P04LogP2 * (q11EdgeS001G006082P04LogY ^ 2)) = N3.frac (27026374248338468232437828154799902739171133517264849408849792595569) (631610161336805449882463869876199661812202623178025370389815849278371441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (631610161336805449882463869876199661812202623178025370389815849278371441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631610161336805449882463869876199661812202623178025370389815849278371441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27026374248338468232437828154799902739171133517264849408849792595569 : Int) * 631610161336805449882463869876199661812202623178025370389815849278371441 = (27026374248338468232437828154799902739171133517264849408849792595569 : Int) * 631610161336805449882463869876199661812202623178025370389815849278371441 := rfl
  have hBridge19 : (q11EdgeS001G006082P04LogP2 * (q11EdgeS001G006082P04LogY ^ 2)) = q11EdgeS001G006082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 2 q11EdgeS001G006082P04LogP2 q11EdgeS001G006082P04LogP3 q11EdgeS001G006082P04LogP2_exact hBridge19
theorem q11EdgeS001G006082P04LogP4_exact : (q11EdgeS001G006082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P04LogP4 := by
  have hBridge1 : q11EdgeS001G006082P04LogP4 = N3.frac (811055141649598321149406821649405903509305192886160058483833930443098095462603801773573441) (541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721) := rfl
  have hBridge2 : q11EdgeS001G006082P04LogP3 = N3.frac (27026374248338468232437828154799902739171133517264849408849792595569) (631610161336805449882463869876199661812202623178025370389815849278371441) := rfl
  have hBridge3 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt4 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge8 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge10 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge9.trans hBridge8
  have hInt11 : (631610161336805449882463869876199661812202623178025370389815849278371441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27026374248338468232437828154799902739171133517264849408849792595569 : Int) * (30009765061233121166289 : Int) * (541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721 : Int) = (811055141649598321149406821649405903509305192886160058483833930443098095462603801773573441 : Int) * 631610161336805449882463869876199661812202623178025370389815849278371441 * 857991600220962610480081 := rfl
  have hBridge15 : (q11EdgeS001G006082P04LogP3 * (q11EdgeS001G006082P04LogY ^ 2)) = N3.frac (811055141649598321149406821649405903509305192886160058483833930443098095462603801773573441) (541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (811055141649598321149406821649405903509305192886160058483833930443098095462603801773573441 : Int) * 541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721 = (811055141649598321149406821649405903509305192886160058483833930443098095462603801773573441 : Int) * 541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721 := rfl
  have hBridge19 : (q11EdgeS001G006082P04LogP3 * (q11EdgeS001G006082P04LogY ^ 2)) = q11EdgeS001G006082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 3 q11EdgeS001G006082P04LogP3 q11EdgeS001G006082P04LogP4 q11EdgeS001G006082P04LogP3_exact hBridge19
theorem q11EdgeS001G006082P04LogP5_exact : (q11EdgeS001G006082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P04LogP5 := by
  have hBridge1 : q11EdgeS001G006082P04LogP5 = N3.frac (24339574252609595723259770657204125767824126384751002898071541857978069288726376133115030940093525708265114930449) (464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401) := rfl
  have hBridge2 : q11EdgeS001G006082P04LogP4 = N3.frac (811055141649598321149406821649405903509305192886160058483833930443098095462603801773573441) (541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721) := rfl
  have hBridge3 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt4 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge8 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge10 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge9.trans hBridge8
  have hInt11 : (541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (811055141649598321149406821649405903509305192886160058483833930443098095462603801773573441 : Int) * (30009765061233121166289 : Int) * (464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401 : Int) = (24339574252609595723259770657204125767824126384751002898071541857978069288726376133115030940093525708265114930449 : Int) * 541916213041186076888100646790260656861279219453888503690077752253188783375924352890230849766721 * 857991600220962610480081 := rfl
  have hBridge15 : (q11EdgeS001G006082P04LogP4 * (q11EdgeS001G006082P04LogY ^ 2)) = N3.frac (24339574252609595723259770657204125767824126384751002898071541857978069288726376133115030940093525708265114930449) (464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24339574252609595723259770657204125767824126384751002898071541857978069288726376133115030940093525708265114930449 : Int) * 464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401 = (24339574252609595723259770657204125767824126384751002898071541857978069288726376133115030940093525708265114930449 : Int) * 464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401 := rfl
  have hBridge19 : (q11EdgeS001G006082P04LogP4 * (q11EdgeS001G006082P04LogY ^ 2)) = q11EdgeS001G006082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 4 q11EdgeS001G006082P04LogP4 q11EdgeS001G006082P04LogP5 q11EdgeS001G006082P04LogP4_exact hBridge19
theorem q11EdgeS001G006082P04LogP6_exact : (q11EdgeS001G006082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P04LogP6 := by
  have hBridge1 : q11EdgeS001G006082P04LogP6 = N3.frac (730424905011252703745962154952236485632820351792886687927902792068410144671950253180672086083500941799550647768786613601787897998433761) (398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481) := rfl
  have hBridge2 : q11EdgeS001G006082P04LogP5 = N3.frac (24339574252609595723259770657204125767824126384751002898071541857978069288726376133115030940093525708265114930449) (464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401) := rfl
  have hBridge3 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hInt4 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge8 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge10 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge9.trans hBridge8
  have hInt11 : (464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24339574252609595723259770657204125767824126384751002898071541857978069288726376133115030940093525708265114930449 : Int) * (30009765061233121166289 : Int) * (398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481 : Int) = (730424905011252703745962154952236485632820351792886687927902792068410144671950253180672086083500941799550647768786613601787897998433761 : Int) * 464959558812891329102004685418491655233440299478090714178569482159113507331596928792185771649792168870467479888667184401 * 857991600220962610480081 := rfl
  have hBridge15 : (q11EdgeS001G006082P04LogP5 * (q11EdgeS001G006082P04LogY ^ 2)) = N3.frac (730424905011252703745962154952236485632820351792886687927902792068410144671950253180672086083500941799550647768786613601787897998433761) (398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (730424905011252703745962154952236485632820351792886687927902792068410144671950253180672086083500941799550647768786613601787897998433761 : Int) * 398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481 = (730424905011252703745962154952236485632820351792886687927902792068410144671950253180672086083500941799550647768786613601787897998433761 : Int) * 398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481 := rfl
  have hBridge19 : (q11EdgeS001G006082P04LogP5 * (q11EdgeS001G006082P04LogY ^ 2)) = q11EdgeS001G006082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04LogY ^ 2) 5 q11EdgeS001G006082P04LogP5 q11EdgeS001G006082P04LogP6 q11EdgeS001G006082P04LogP5_exact hBridge19
def q11EdgeS001G006082P04LogPositive : QI := ⟨((1108085712331 : Rat) / 1099511627776), ((554042856947 : Rat) / 549755813888)⟩
theorem q11EdgeS001G006082P04LogPositive_exact : logPos q11EdgeS001G006082P04LogArgument q11EdgeS001G006082P04LogK = q11EdgeS001G006082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P04LogArgument q11EdgeS001G006082P04LogK q11EdgeS001G006082P04LogDown q11EdgeS001G006082P04LogUp q11EdgeS001G006082P04LogY q11EdgeS001G006082P04LogH0 q11EdgeS001G006082P04LogP6 q11EdgeS001G006082P04LogPositive
    q11EdgeS001G006082P04LogDown_exact q11EdgeS001G006082P04LogUp_exact q11EdgeS001G006082P04LogY_exact q11EdgeS001G006082P04LogH0_exact q11EdgeS001G006082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P04LogDown = N3.frac (376522546121) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082P04LogUp = N3.frac (753045092243) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P04LogY = N3.frac (-173233267767) (926278360009) := rfl
  have hBridge7 : q11EdgeS001G006082P04LogH0 = N3.frac (25877344376704347345421008668942460000117905489749968697676176552602096647805798238313105689917580430488793947633313122516) (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055) := rfl
  have hBridge8 : q11EdgeS001G006082P04LogP6 = N3.frac (730424905011252703745962154952236485632820351792886687927902792068410144671950253180672086083500941799550647768786613601787897998433761) (398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376522546121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376522546120 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926278360009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926278360008 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173233267767 : Int) * 1 < (0 : Int) * 926278360009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173233267766 rfl
  have hBridge16 : q11EdgeS001G006082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082P04LogY) = N3.frac (173233267767) (926278360009) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173233267767) (926278360009))
  have hInt18 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173233267767 : Int) * (25877344376704347345421008668942460000117905489749968697676176552602096647805798238313105689917580430488793947633313122516 : Int) * (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 : Int) = (-4482816927508495920682293236094137429916111973277055601284405363393685969194954939232871116366863482875624372623250708082169104741772 : Int) * 926278360009 * 25572775734709023100610257698017041037839216471294989279821321518751242903237831083570217440738569287875711393876695142055 := rfl
  have hBridge22 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0) = N3.frac (-4482816927508495920682293236094137429916111973277055601284405363393685969194954939232871116366863482875624372623250708082169104741772) (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4482816927508495920682293236094137429916111973277055601284405363393685969194954939232871116366863482875624372623250708082169104741772 : Int) * (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 : Int) = (-8965633855016991841364586472188274859832223946554111202568810726787371938389909878465742232733726965751248745246501416164338209483544 : Int) * 1 * 23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) = N3.frac (-8965633855016991841364586472188274859832223946554111202568810726787371938389909878465742232733726965751248745246501416164338209483544) (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369521519153970603300938287818272692431225084222527284353878590092054921308049676412002032874851275082226249704376397864950230315068890205484395672130908329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173233267767 : Int) * (730424905011252703745962154952236485632820351792886687927902792068410144671950253180672086083500941799550647768786613601787897998433761 : Int) * (369521519153970603300938287818272692431225084222527284353878590092054921308049676412002032874851275082226249704376397864950230315068890205484395672130908329 : Int) = (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687 : Int) * 926278360009 * 398931395903905409965318782928907918549306185837682236991199330144271239734836550920166702282205723516726006848228499911534340299027477164416481 := rfl
  have hBridge32 : ((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) = N3.frac (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687) (369521519153970603300938287818272692431225084222527284353878590092054921308049676412002032874851275082226249704376397864950230315068890205484395672130908329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926278360009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173233267767 : Int) * (-173233267767 : Int) * (857991600220962610480081 : Int) = (30009765061233121166289 : Int) * 926278360009 * 926278360009 := rfl
  have hBridge37 : (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) = N3.frac (30009765061233121166289) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082P04LogY ^ 2) = (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogY) := pow_two q11EdgeS001G006082P04LogY
  have hBridge39 : (q11EdgeS001G006082P04LogY ^ 2) = N3.frac (30009765061233121166289) (857991600220962610480081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 857991600220962610480081 - (30009765061233121166289 : Int) * 1) * (857991600220962610480081 : Int) = (827981835159729489313792 : Int) * 1 * 857991600220962610480081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2)) = N3.frac (827981835159729489313792) (857991600220962610480081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (369521519153970603300938287818272692431225084222527284353878590092054921308049676412002032874851275082226249704376397864950230315068890205484395672130908329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (857991600220962610480081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (356596854189855867366665258448570502007216962187729798650380258652626025395357836312040629741782540697483436111884634065812684025929471058717963829618147328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (827981835159729489313792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687 : Int) * 857991600220962610480081 * (356596854189855867366665258448570502007216962187729798650380258652626025395357836312040629741782540697483436111884634065812684025929471058717963829618147328 : Int) = (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687 : Int) * 369521519153970603300938287818272692431225084222527284353878590092054921308049676412002032874851275082226249704376397864950230315068890205484395672130908329 * (827981835159729489313792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))) = N3.frac (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687) (356596854189855867366665258448570502007216962187729798650380258652626025395357836312040629741782540697483436111884634065812684025929471058717963829618147328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (356596854189855867366665258448570502007216962187729798650380258652626025395357836312040629741782540697483436111884634065812684025929471058717963829618147328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687 : Int) * (178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664 : Int) = (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687 : Int) * 1 * 356596854189855867366665258448570502007216962187729798650380258652626025395357836312040629741782540697483436111884634065812684025929471058717963829618147328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2)))) = N3.frac (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687) (178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G006082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G006082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G006082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753045092243 : Int) * 549755813888 - (376522546121 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G006082P04LogUp - q11EdgeS001G006082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753045092242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376522546121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753045092242 : Int) = (1 : Int) * 1099511627776 * (376522546121 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082P04LogUp - q11EdgeS001G006082P04LogDown) / q11EdgeS001G006082P04LogDown) = N3.frac (1) (753045092242) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8965633855016991841364586472188274859832223946554111202568810726787371938389909878465742232733726965751248745246501416164338209483544 : Int) * 178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664 - (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687 : Int) * 23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495) * (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) = (-3711690993282948612457187179202209550220239426028690815419987962066573872092121167370791682799544615921657892250500653842957244011450507428782474855561612209 : Int) * 23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 * 178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) = N3.frac (-3711690993282948612457187179202209550220239426028690815419987962066573872092121167370791682799544615921657892250500653842957244011450507428782474855561612209) (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3711690993282948612457187179202209550220239426028690815419987962066573872092121167370791682799544615921657892250500653842957244011450507428782474855561612209 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520) * (935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 : Int) = (942505333997774096354458596563814781139491355931396541056213749281724909757837302001884378910747647317953395828238099859178558506697120081420338947329728593222766380256543 : Int) * 9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) + ((q11EdgeS001G006082P04LogK : Rat) * L2.lo)) = N3.frac (942505333997774096354458596563814781139491355931396541056213749281724909757837302001884378910747647317953395828238099859178558506697120081420338947329728593222766380256543) (935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8965633855016991841364586472188274859832223946554111202568810726787371938389909878465742232733726965751248745246501416164338209483544 : Int) * 178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664 + (126533893153499879776126985933889128211137416445544278135704150769133818373935166583350810917525592971558240205208512538763687243902759065925881687 : Int) * 23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495) * (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) = (-3711690979364220365572200403828241097492435322803575006410117367139117287487401146237923358630955414993842665379094231270020864747444910599478977603714626639 : Int) * 23687508768424223976447765707602092343864560746056662694572129692940002418041538052175584435602851105686528957344300620947562686078495 * 178298427094927933683332629224285251003608481093864899325190129326313012697678918156020314870891270348741718055942317032906342012964735529358981914809073664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) = N3.frac (-3711690979364220365572200403828241097492435322803575006410117367139117287487401146237923358630955414993842665379094231270020864747444910599478977603714626639) (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753045092242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3711690979364220365572200403828241097492435322803575006410117367139117287487401146237923358630955414993842665379094231270020864747444910599478977603714626639 : Int) * 753045092242 + (1 : Int) * 9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520) * (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) = (-3711690979351198019910236208060814252312733398298222011253929370052897699168137423681040244864090304363365754845554252838078368724537739493223995137935488079 : Int) * 9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 * 753045092242 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) + ((q11EdgeS001G006082P04LogUp - q11EdgeS001G006082P04LogDown) / q11EdgeS001G006082P04LogDown)) = N3.frac (-3711690979351198019910236208060814252312733398298222011253929370052897699168137423681040244864090304363365754845554252838078368724537739493223995137935488079) (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3711690979351198019910236208060814252312733398298222011253929370052897699168137423681040244864090304363365754845554252838078368724537739493223995137935488079 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520) * (935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 : Int) = (942505335326409368625287205851251969346418905002245023357587757930978880080422852111332417901931785859695183933320081588995039550805169742024642053547327035131553917891297 : Int) * 9806413490221036352583294607335688805198466460162569462885457112947215698372340498581117317899019869180794493076827436809848810713060454114744005314499051520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) + ((q11EdgeS001G006082P04LogUp - q11EdgeS001G006082P04LogDown) / q11EdgeS001G006082P04LogDown)) + ((q11EdgeS001G006082P04LogK : Rat) * L2.hi)) = N3.frac (942505335326409368625287205851251969346418905002245023357587757930978880080422852111332417901931785859695183933320081588995039550805169742024642053547327035131553917891297) (935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108085712331 : Int) * 935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 ≤ (942505333997774096354458596563814781139491355931396541056213749281724909757837302001884378910747647317953395828238099859178558506697120081420338947329728593222766380256543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288065607368388807181001773872087955686476445737245176431407394509254167497158230520038745030850473078047470419900154192251297271459189225292997451742424537638982404538368 rfl
  have hInt115 : (942505333997774096354458596563814781139491355931396541056213749281724909757837302001884378910747647317953395828238099859178558506697120081420338947329728593222766380256543 : Int) * 1099511627776 < ((1108085712331 : Int)+1) * 935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647146860799968694095328659719343548105186386538390491644674559774194595241292821056682190590317651042740578617730636213961396010960058794377870975009575462361017595461631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) + ((q11EdgeS001G006082P04LogK : Rat) * L2.lo))) = N3.frac (1108085712331) 1099511627776 := root129_rdn_cert (1108085712331 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108085713894 : Int)-1) * 935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 < (942505335326409368625287205851251969346418905002245023357587757930978880080422852111332417901931785859695183933320081588995039550805169742024642053547327035131553917891297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336121263501691931493238776811459231695863555837194492910930761179120787892243975769926386549052958106679143319016846247514126488275430646801204185770786560970213893865471 rfl
  have hInt119 : (942505335326409368625287205851251969346418905002245023357587757930978880080422852111332417901931785859695183933320081588995039550805169742024642053547327035131553917891297 : Int) * 1099511627776 ≤ (1108085713894 : Int) * 935212468168357501276330433591431503791662832275635668076081954283448762738451051576720935621168124120788049037630790406212693282419248019670868426752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599091204666665569783091656779972272095799276438441175165151193104327974846207075806794549072115166014108905718613944158698566794143817372869664240981213439029786106134528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) + ((q11EdgeS001G006082P04LogUp - q11EdgeS001G006082P04LogDown) / q11EdgeS001G006082P04LogDown)) + ((q11EdgeS001G006082P04LogK : Rat) * L2.hi))) = N3.frac (1108085713894) 1099511627776 := root129_rup_cert (1108085713894 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082P04LogPositive.lo = N3.frac (1108085712331) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G006082P04LogPositive.hi = N3.frac (554042856947) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108085712331 : Int) * 1099511627776 = (1108085712331 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) + ((q11EdgeS001G006082P04LogK : Rat) * L2.lo))) = q11EdgeS001G006082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108085713894 : Int) * 549755813888 = (554042856947 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082P04LogY * q11EdgeS001G006082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P04LogY) * q11EdgeS001G006082P04LogP6) / ((1 : Rat) - (q11EdgeS001G006082P04LogY ^ 2))))) + ((q11EdgeS001G006082P04LogUp - q11EdgeS001G006082P04LogDown) / q11EdgeS001G006082P04LogDown)) + ((q11EdgeS001G006082P04LogK : Rat) * L2.hi))) = q11EdgeS001G006082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082P04LogValue : QI := ⟨((1108085712331 : Rat) / 1099511627776), ((554042856947 : Rat) / 549755813888)⟩
theorem q11EdgeS001G006082P04LogValue_exact : logI q11EdgeS001G006082P04LogArgument = q11EdgeS001G006082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P04LogArgument q11EdgeS001G006082P04LogK q11EdgeS001G006082P04LogPositive q11EdgeS001G006082P04LogValue q11EdgeS001G006082P04LogK_exact q11EdgeS001G006082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P04LogArgument = N3.frac (68663546623764684221182940903902016464492121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (68663546623764684221182940903902016464492121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68663546623764684221182940903902016464492120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P04LogPositive.lo = N3.frac (1108085712331) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082P04LogPositive.hi = N3.frac (554042856947) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G006082P04LogValue.lo = N3.frac (1108085712331) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082P04LogValue.hi = N3.frac (554042856947) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1108085712331 : Int) * 1099511627776 = (1108085712331 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082P04LogPositive.lo = q11EdgeS001G006082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554042856947 : Int) * 549755813888 = (554042856947 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G006082P04LogPositive.hi = q11EdgeS001G006082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P04AtanMagnitude : Rat := ((8276269887359430386011 : Rat) / 408538095350000000000)
def q11EdgeS001G006082P04AtanReduced : Rat := ((408538095350000000000 : Rat) / 8276269887359430386011)
def q11EdgeS001G006082P04AtanRatio : Rat := ((408538095350000000000 : Rat) / 8276269887359430386011)
def q11EdgeS001G006082P04AtanDown : Rat := ((27137369391 : Rat) / 549755813888)
def q11EdgeS001G006082P04AtanUp : Rat := ((54274738783 : Rat) / 1099511627776)
def q11EdgeS001G006082P04AtanIndex : Nat := 0
theorem q11EdgeS001G006082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P04AtanArgument = q11EdgeS001G006082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P04AtanArgument = N3.frac (8276269887359430386011) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (8276269887359430386011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276269887359430386011 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P04AtanMagnitude = N3.frac (8276269887359430386011) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8276269887359430386011 : Int) * 408538095350000000000 = (8276269887359430386011 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082P04AtanArgument = q11EdgeS001G006082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P04AtanMagnitude = q11EdgeS001G006082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P04AtanMagnitude = N3.frac (8276269887359430386011) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (8276269887359430386011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7867731792009430386010 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (8276269887359430386011 : Int) = (408538095350000000000 : Int) * 1 * (8276269887359430386011 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P04AtanMagnitude) = N3.frac (408538095350000000000) (8276269887359430386011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P04AtanReduced = N3.frac (408538095350000000000) (8276269887359430386011) := rfl
  have hInt14 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 8276269887359430386011 = (408538095350000000000 : Int) * 8276269887359430386011 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P04AtanMagnitude) = q11EdgeS001G006082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P04AtanIndex_exact : atIdx q11EdgeS001G006082P04AtanReduced = q11EdgeS001G006082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P04AtanReduced = N3.frac (408538095350000000000) (8276269887359430386011) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8276269887359430386011 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8276269887359430386010 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 8276269887359430386011 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007965124559430386010 rfl
  have hBridge13 : q11EdgeS001G006082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P04AtanIndex]
theorem q11EdgeS001G006082P04AtanRatio_exact : (q11EdgeS001G006082P04AtanReduced - (q11EdgeS001G006082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P04AtanReduced * ((q11EdgeS001G006082P04AtanIndex : Rat) / 4)) = q11EdgeS001G006082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P04AtanReduced = N3.frac (408538095350000000000) (8276269887359430386011) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 8276269887359430386011) * (8276269887359430386011 : Int) = (408538095350000000000 : Int) * 8276269887359430386011 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P04AtanReduced - ((q11EdgeS001G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (8276269887359430386011) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8276269887359430386011 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P04AtanReduced * ((q11EdgeS001G006082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P04AtanReduced * ((q11EdgeS001G006082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (8276269887359430386011 : Int) = (408538095350000000000 : Int) * 8276269887359430386011 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P04AtanReduced - ((q11EdgeS001G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P04AtanReduced * ((q11EdgeS001G006082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (8276269887359430386011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P04AtanRatio = N3.frac (408538095350000000000) (8276269887359430386011) := rfl
  have hInt35 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8276269887359430386011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 8276269887359430386011 = (408538095350000000000 : Int) * 8276269887359430386011 := rfl
  have hBridge38 : ((q11EdgeS001G006082P04AtanReduced - ((q11EdgeS001G006082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P04AtanReduced * ((q11EdgeS001G006082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P04AtanDown_exact : rdn q11EdgeS001G006082P04AtanRatio = q11EdgeS001G006082P04AtanDown := by
  have hBridge1 : q11EdgeS001G006082P04AtanRatio = N3.frac (408538095350000000000) (8276269887359430386011) := rfl
  have hInt2 : 0 < (8276269887359430386011 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54274738782 : Int) * 8276269887359430386011 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019548496539548021398 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((54274738782 : Int)+1) * 8276269887359430386011 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7256721390819882364612 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P04AtanRatio) = N3.frac (54274738782) 1099511627776 := root129_rdn_cert (54274738782 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54274738782 : Int) * 549755813888 = (27137369391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P04AtanRatio) = q11EdgeS001G006082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P04AtanUp_exact : rup q11EdgeS001G006082P04AtanRatio = q11EdgeS001G006082P04AtanUp := by
  have hBridge1 : q11EdgeS001G006082P04AtanRatio = N3.frac (408538095350000000000) (8276269887359430386011) := rfl
  have hInt2 : 0 < (8276269887359430386011 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54274738783 : Int)-1) * 8276269887359430386011 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019548496539548021397 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (54274738783 : Int) * 8276269887359430386011 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7256721390819882364613 rfl
  have hBridge5 : (rup q11EdgeS001G006082P04AtanRatio) = N3.frac (54274738783) 1099511627776 := root129_rup_cert (54274738783 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P04AtanUp = N3.frac (54274738783) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54274738783 : Int) * 1099511627776 = (54274738783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P04AtanRatio) = q11EdgeS001G006082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P04AtanH0 : Rat := ((88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183 : Rat) / (35 * 2 ^ 390))
def q11EdgeS001G006082P04AtanH1 : Rat := ((291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891 : Rat) / (105 * 2 ^ 312))
def q11EdgeS001G006082P04AtanH2 : Rat := ((192913188995191620949584552176059212501502895675601942536275858705549783 : Rat) / (35 * 2 ^ 234))
def q11EdgeS001G006082P04AtanH3 : Rat := ((91171084058617333148330344424712814905295389621 : Rat) / (7 * 2 ^ 156))
def q11EdgeS001G006082P04AtanH4 : Rat := ((301628915689368907004005 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G006082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P04AtanP1 : Rat := ((736436817463583710881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G006082P04AtanP2 : Rat := ((542339186115891714123413668548198597796161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G006082P04AtanP3 : Rat := ((399398544208977499521507100999620492917879683433642104795727841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G006082P04AtanP4 : Rat := ((294131792796847831817104634485870697763610889136404065613391593282773096006106337921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G006082P04AtanP5 : Rat := ((216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G006082P04AtanP6 : Rat := ((159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G006082P04AtanH6_exact : hsum (-q11EdgeS001G006082P04AtanDown ^ 2) 6 0 = q11EdgeS001G006082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge8 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (-736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P04AtanH5_exact : hsum (-q11EdgeS001G006082P04AtanDown ^ 2) 5 1 = q11EdgeS001G006082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge8 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (-736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-736436817463583710881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH6)) = q11EdgeS001G006082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P04AtanDown ^ 2) 5 0 q11EdgeS001G006082P04AtanH6 q11EdgeS001G006082P04AtanH5 q11EdgeS001G006082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7b0e18b2217cc4af : q11EdgeS001G006082P04AtanH4 = N3.frac (301628915689368907004005) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanH4_exact : hsum (-q11EdgeS001G006082P04AtanDown ^ 2) 4 2 = q11EdgeS001G006082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge8 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (-736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P04AtanH4 = N3.frac (301628915689368907004005) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b0e18b2217cc4af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-736436817463583710881 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-66948801587598519171 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH5) = N3.frac (-66948801587598519171) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-66948801587598519171 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301628915689368907004005 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH5)) = N3.frac (301628915689368907004005) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301628915689368907004005 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301628915689368907004005 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH5)) = q11EdgeS001G006082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P04AtanDown ^ 2) 4 1 q11EdgeS001G006082P04AtanH5 q11EdgeS001G006082P04AtanH4 q11EdgeS001G006082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e04ae657ba757f4 : q11EdgeS001G006082P04AtanH3 = N3.frac (91171084058617333148330344424712814905295389621) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanH3_exact : hsum (-q11EdgeS001G006082P04AtanDown ^ 2) 3 3 = q11EdgeS001G006082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge8 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (-736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P04AtanH3 = N3.frac (91171084058617333148330344424712814905295389621) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e04ae657ba757f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P04AtanH4 = N3.frac (301628915689368907004005) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b0e18b2217cc4af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-736436817463583710881 : Int) * (301628915689368907004005 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-24681182080585605628565374293553403314342045 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH4) = N3.frac (-24681182080585605628565374293553403314342045) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-24681182080585605628565374293553403314342045 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91171084058617333148330344424712814905295389621 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH4)) = N3.frac (91171084058617333148330344424712814905295389621) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91171084058617333148330344424712814905295389621 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91171084058617333148330344424712814905295389621 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH4)) = q11EdgeS001G006082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P04AtanDown ^ 2) 3 2 q11EdgeS001G006082P04AtanH4 q11EdgeS001G006082P04AtanH3 q11EdgeS001G006082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9397a29142bff8ee : q11EdgeS001G006082P04AtanH2 = N3.frac (192913188995191620949584552176059212501502895675601942536275858705549783) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanH2_exact : hsum (-q11EdgeS001G006082P04AtanDown ^ 2) 2 4 = q11EdgeS001G006082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge8 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (-736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P04AtanH2 = N3.frac (192913188995191620949584552176059212501502895675601942536275858705549783) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9397a29142bff8ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P04AtanH3 = N3.frac (91171084058617333148330344424712814905295389621) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2e04ae657ba757f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-736436817463583710881 : Int) * (91171084058617333148330344424712814905295389621 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-67141742988833019717722393539500033425631109033776201654963912166101 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH3) = N3.frac (-67141742988833019717722393539500033425631109033776201654963912166101) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-67141742988833019717722393539500033425631109033776201654963912166101 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192913188995191620949584552176059212501502895675601942536275858705549783 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH3)) = N3.frac (192913188995191620949584552176059212501502895675601942536275858705549783) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192913188995191620949584552176059212501502895675601942536275858705549783 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192913188995191620949584552176059212501502895675601942536275858705549783 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH3)) = q11EdgeS001G006082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P04AtanDown ^ 2) 2 3 q11EdgeS001G006082P04AtanH3 q11EdgeS001G006082P04AtanH2 q11EdgeS001G006082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5c9890645882d117 : q11EdgeS001G006082P04AtanH1 = N3.frac (291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanH1_exact : hsum (-q11EdgeS001G006082P04AtanDown ^ 2) 1 5 = q11EdgeS001G006082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge8 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (-736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P04AtanH1 = N3.frac (291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5c9890645882d117
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P04AtanH2 = N3.frac (192913188995191620949584552176059212501502895675601942536275858705549783) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9397a29142bff8ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-736436817463583710881 : Int) * (192913188995191620949584552176059212501502895675601942536275858705549783 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-142068374950369757669461188382393417771183493585856618287294456513435705964174308512424288823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH2) = N3.frac (-142068374950369757669461188382393417771183493585856618287294456513435705964174308512424288823) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-142068374950369757669461188382393417771183493585856618287294456513435705964174308512424288823 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH2)) = N3.frac (291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH2)) = q11EdgeS001G006082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P04AtanDown ^ 2) 1 4 q11EdgeS001G006082P04AtanH2 q11EdgeS001G006082P04AtanH1 q11EdgeS001G006082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21b3cc5aa3b39457 : q11EdgeS001G006082P04AtanH0 = N3.frac (88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanH0_exact : hsum (-q11EdgeS001G006082P04AtanDown ^ 2) 0 6 = q11EdgeS001G006082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge8 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (-736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P04AtanH0 = N3.frac (88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21b3cc5aa3b39457
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P04AtanH1 = N3.frac (291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5c9890645882d117
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-736436817463583710881 : Int) * (291603272442460816054435990325221272915024958435191051036335211449903796016179427272914574956891 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-71582461973164062055423523034433242114225861203653041608067301614938681528321553369792374368422572284991120127543657 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH1) = N3.frac (-71582461973164062055423523034433242114225861203653041608067301614938681528321553369792374368422572284991120127543657) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-71582461973164062055423523034433242114225861203653041608067301614938681528321553369792374368422572284991120127543657 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH1)) = N3.frac (88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P04AtanDown ^ 2)) * q11EdgeS001G006082P04AtanH1)) = q11EdgeS001G006082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P04AtanDown ^ 2) 0 5 q11EdgeS001G006082P04AtanH1 q11EdgeS001G006082P04AtanH0 q11EdgeS001G006082P04AtanH1_exact hBridge33
theorem q11EdgeS001G006082P04AtanP0_exact : (q11EdgeS001G006082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cc3773a9254bdd60 : q11EdgeS001G006082P04AtanP1 = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanP1_exact : (q11EdgeS001G006082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P04AtanP1 = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc3773a9254bdd60
  have hBridge2 : q11EdgeS001G006082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge10 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (736436817463583710881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P04AtanP0 * (q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (736436817463583710881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (736436817463583710881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P04AtanP0 * (q11EdgeS001G006082P04AtanDown ^ 2)) = q11EdgeS001G006082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04AtanDown ^ 2) 0 q11EdgeS001G006082P04AtanP0 q11EdgeS001G006082P04AtanP1 q11EdgeS001G006082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56acf55eaa6602e5 : q11EdgeS001G006082P04AtanP2 = N3.frac (542339186115891714123413668548198597796161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanP2_exact : (q11EdgeS001G006082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P04AtanP2 = N3.frac (542339186115891714123413668548198597796161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_56acf55eaa6602e5
  have hBridge2 : q11EdgeS001G006082P04AtanP1 = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc3773a9254bdd60
  have hBridge3 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge10 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (736436817463583710881 : Int) * (736436817463583710881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (542339186115891714123413668548198597796161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P04AtanP1 * (q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (542339186115891714123413668548198597796161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542339186115891714123413668548198597796161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (542339186115891714123413668548198597796161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P04AtanP1 * (q11EdgeS001G006082P04AtanDown ^ 2)) = q11EdgeS001G006082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04AtanDown ^ 2) 1 q11EdgeS001G006082P04AtanP1 q11EdgeS001G006082P04AtanP2 q11EdgeS001G006082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d15933ec8b6ad27 : q11EdgeS001G006082P04AtanP3 = N3.frac (399398544208977499521507100999620492917879683433642104795727841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanP3_exact : (q11EdgeS001G006082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P04AtanP3 = N3.frac (399398544208977499521507100999620492917879683433642104795727841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d15933ec8b6ad27
  have hBridge2 : q11EdgeS001G006082P04AtanP2 = N3.frac (542339186115891714123413668548198597796161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_56acf55eaa6602e5
  have hBridge3 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge10 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542339186115891714123413668548198597796161 : Int) * (736436817463583710881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (399398544208977499521507100999620492917879683433642104795727841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P04AtanP2 * (q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (399398544208977499521507100999620492917879683433642104795727841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (399398544208977499521507100999620492917879683433642104795727841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (399398544208977499521507100999620492917879683433642104795727841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P04AtanP2 * (q11EdgeS001G006082P04AtanDown ^ 2)) = q11EdgeS001G006082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04AtanDown ^ 2) 2 q11EdgeS001G006082P04AtanP2 q11EdgeS001G006082P04AtanP3 q11EdgeS001G006082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2f831b9acfaaa49 : q11EdgeS001G006082P04AtanP4 = N3.frac (294131792796847831817104634485870697763610889136404065613391593282773096006106337921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanP4_exact : (q11EdgeS001G006082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P04AtanP4 = N3.frac (294131792796847831817104634485870697763610889136404065613391593282773096006106337921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2f831b9acfaaa49
  have hBridge2 : q11EdgeS001G006082P04AtanP3 = N3.frac (399398544208977499521507100999620492917879683433642104795727841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d15933ec8b6ad27
  have hBridge3 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge10 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (399398544208977499521507100999620492917879683433642104795727841 : Int) * (736436817463583710881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (294131792796847831817104634485870697763610889136404065613391593282773096006106337921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P04AtanP3 * (q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (294131792796847831817104634485870697763610889136404065613391593282773096006106337921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294131792796847831817104634485870697763610889136404065613391593282773096006106337921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (294131792796847831817104634485870697763610889136404065613391593282773096006106337921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P04AtanP3 * (q11EdgeS001G006082P04AtanDown ^ 2)) = q11EdgeS001G006082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04AtanDown ^ 2) 3 q11EdgeS001G006082P04AtanP3 q11EdgeS001G006082P04AtanP4 q11EdgeS001G006082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0498b383450e8137 : q11EdgeS001G006082P04AtanP5 = N3.frac (216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanP5_exact : (q11EdgeS001G006082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P04AtanP5 = N3.frac (216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0498b383450e8137
  have hBridge2 : q11EdgeS001G006082P04AtanP4 = N3.frac (294131792796847831817104634485870697763610889136404065613391593282773096006106337921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2f831b9acfaaa49
  have hBridge3 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge10 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294131792796847831817104634485870697763610889136404065613391593282773096006106337921 : Int) * (736436817463583710881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P04AtanP4 * (q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P04AtanP4 * (q11EdgeS001G006082P04AtanDown ^ 2)) = q11EdgeS001G006082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04AtanDown ^ 2) 4 q11EdgeS001G006082P04AtanP4 q11EdgeS001G006082P04AtanP5 q11EdgeS001G006082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f53eb03975ea91df : q11EdgeS001G006082P04AtanP6 = N3.frac (159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanP6_exact : (q11EdgeS001G006082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P04AtanP6 = N3.frac (159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f53eb03975ea91df
  have hBridge2 : q11EdgeS001G006082P04AtanP5 = N3.frac (216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0498b383450e8137
  have hBridge3 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27137369391 : Int) * (27137369391 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (736436817463583710881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P04AtanDown ^ 2) = (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanDown) := pow_two q11EdgeS001G006082P04AtanDown
  have hBridge10 : (q11EdgeS001G006082P04AtanDown ^ 2) = N3.frac (736436817463583710881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216609481402168852889583966809975395878625685253748812618179343657035482058209388678887693826310550618401 : Int) * (736436817463583710881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P04AtanP5 * (q11EdgeS001G006082P04AtanDown ^ 2)) = N3.frac (159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P04AtanP5 * (q11EdgeS001G006082P04AtanDown ^ 2)) = q11EdgeS001G006082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P04AtanDown ^ 2) 5 q11EdgeS001G006082P04AtanP5 q11EdgeS001G006082P04AtanP6 q11EdgeS001G006082P04AtanP5_exact hBridge19
def q11EdgeS001G006082P04AtanSeries : QI := ⟨((9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Rat) / (455 * 2 ^ 507)), ((9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS001G006082P04AtanShifted : QI := ⟨((9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Rat) / (455 * 2 ^ 507)), ((9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS001G006082P04AtanPositive : QI := ⟨((5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS001G006082P04AtanValue : QI := ⟨((1672878106177 : Rat) / 1099511627776), ((1672878106179 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33dad78e05f311d0 : q11EdgeS001G006082P04AtanSeries.lo = N3.frac (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04ec1eae0ab24149 : q11EdgeS001G006082P04AtanSeries.hi = N3.frac (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanSeries_exact : atser q11EdgeS001G006082P04AtanRatio = q11EdgeS001G006082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P04AtanRatio q11EdgeS001G006082P04AtanDown q11EdgeS001G006082P04AtanUp q11EdgeS001G006082P04AtanH0 q11EdgeS001G006082P04AtanP6 q11EdgeS001G006082P04AtanSeries
    q11EdgeS001G006082P04AtanDown_exact q11EdgeS001G006082P04AtanUp_exact q11EdgeS001G006082P04AtanH0_exact q11EdgeS001G006082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P04AtanDown = N3.frac (27137369391) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082P04AtanUp = N3.frac (54274738783) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P04AtanH0 = N3.frac (88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21b3cc5aa3b39457
  have hBridge7 : q11EdgeS001G006082P04AtanP6 = N3.frac (159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f53eb03975ea91df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (27137369391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27137369391 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (27137369391 : Int) * (88188911417950469373449626301287261681264390104638947494596109923895478086625430216198164036573788463121855578159724183 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (2393215065339099475529134836868941479047351458203912260846308611356392486511300196431262569116514531552031975869874307152746682553 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanH0) = N3.frac (2393215065339099475529134836868941479047351458203912260846308611356392486511300196431262569116514531552031975869874307152746682553) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27137369391 : Int) * (159519197116250554118972860956080239475178751772434941522355826848119447557517809054227292395791919954377812998417724942521281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4328931377099433256035003089269230886073665762602862979607653957718652702059213503365570383818370705775054578912783100287034245375509871 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanP6) = N3.frac (4328931377099433256035003089269230886073665762602862979607653957718652702059213503365570383818370705775054578912783100287034245375509871) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4328931377099433256035003089269230886073665762602862979607653957718652702059213503365570383818370705775054578912783100287034245375509871 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4328931377099433256035003089269230886073665762602862979607653957718652702059213503365570383818370705775054578912783100287034245375509871 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanP6) / (13 : Rat)) = N3.frac (4328931377099433256035003089269230886073665762602862979607653957718652702059213503365570383818370705775054578912783100287034245375509871) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((2393215065339099475529134836868941479047351458203912260846308611356392486511300196431262569116514531552031975869874307152746682553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4328931377099433256035003089269230886073665762602862979607653957718652702059213503365570383818370705775054578912783100287034245375509871 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanH0) - ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanP6) / (13 : Rat))) = N3.frac (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((2393215065339099475529134836868941479047351458203912260846308611356392486511300196431262569116514531552031975869874307152746682553 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4328931377099433256035003089269230886073665762602862979607653957718652702059213503365570383818370705775054578912783100287034245375509871 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9402963324232234878223532812525547623280972756707023976700291706563634350354554090507540558783321447843068290616221694129682402001641619928186676334624301 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanH0) + ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanP6) / (13 : Rat))) = N3.frac (9402963324232234878223532812525547623280972756707023976700291706563634350354554090507540558783321447843068290616221694129682402001641619928186676334624301) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54274738783 : Int) * 549755813888 - (27137369391 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G006082P04AtanUp - q11EdgeS001G006082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((9402963324232234878223532812525547623280972756707023976700291706563634350354554090507540558783321447843068290616221694129682402001641619928186676334624301 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanH0) + ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P04AtanUp - q11EdgeS001G006082P04AtanDown)) = N3.frac (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P04AtanSeries.lo = N3.frac (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33dad78e05f311d0
  have hBridge52 : q11EdgeS001G006082P04AtanSeries.hi = N3.frac (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04ec1eae0ab24149
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanH0) - ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanP6) / (13 : Rat))) = q11EdgeS001G006082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanH0) + ((q11EdgeS001G006082P04AtanDown * q11EdgeS001G006082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P04AtanUp - q11EdgeS001G006082P04AtanDown)) = q11EdgeS001G006082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_43fb0a6293d5c751 : q11EdgeS001G006082P04AtanShifted.lo = N3.frac (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ff1e8880f197bc5 : q11EdgeS001G006082P04AtanShifted.hi = N3.frac (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanShifted_exact : atanS q11EdgeS001G006082P04AtanReduced = q11EdgeS001G006082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P04AtanReduced q11EdgeS001G006082P04AtanRatio q11EdgeS001G006082P04AtanIndex q11EdgeS001G006082P04AtanSeries q11EdgeS001G006082P04AtanShifted
    q11EdgeS001G006082P04AtanIndex_exact q11EdgeS001G006082P04AtanRatio_exact q11EdgeS001G006082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P04AtanSeries.lo = N3.frac (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33dad78e05f311d0
  have hBridge5 : q11EdgeS001G006082P04AtanSeries.hi = N3.frac (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04ec1eae0ab24149
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P04AtanSeries.lo) = N3.frac (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P04AtanSeries.hi) = N3.frac (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P04AtanShifted.lo = N3.frac (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43fb0a6293d5c751
  have hBridge17 : q11EdgeS001G006082P04AtanShifted.hi = N3.frac (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ff1e8880f197bc5
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P04AtanSeries.lo) = q11EdgeS001G006082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P04AtanSeries.hi) = q11EdgeS001G006082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c43e6e10e40d8f7f : q11EdgeS001G006082P04AtanPositive.lo = N3.frac (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a04ab1b220f0e231 : q11EdgeS001G006082P04AtanPositive.hi = N3.frac (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G006082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P04AtanPositive_exact : atanP q11EdgeS001G006082P04AtanMagnitude = q11EdgeS001G006082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P04AtanMagnitude q11EdgeS001G006082P04AtanReduced q11EdgeS001G006082P04AtanShifted q11EdgeS001G006082P04AtanPositive
    q11EdgeS001G006082P04AtanReduced_exact q11EdgeS001G006082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P04AtanMagnitude = N3.frac (8276269887359430386011) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (8276269887359430386011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7867731792009430386010 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P04AtanShifted.lo = N3.frac (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43fb0a6293d5c751
  have hBridge24 : q11EdgeS001G006082P04AtanShifted.hi = N3.frac (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ff1e8880f197bc5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (9402963324405623011816523103697254988949416441901800851079266544654566530118902740551851271326624582229529331494849776851879669264511350022678396282666541 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P04AtanShifted.hi) = N3.frac (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (9402963324232234575198336415565219700830756507860861951543688324363225777818777050201851414638376212253141423330272289875861878106824599835789500048933331 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P04AtanShifted.lo) = N3.frac (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P04AtanPositive.lo = N3.frac (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c43e6e10e40d8f7f
  have hBridge46 : q11EdgeS001G006082P04AtanPositive.hi = N3.frac (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a04ab1b220f0e231
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P04AtanShifted.hi) = q11EdgeS001G006082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P04AtanShifted.lo) = q11EdgeS001G006082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P04AtanValue_exact : atanI q11EdgeS001G006082P04AtanArgument = q11EdgeS001G006082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P04AtanArgument q11EdgeS001G006082P04AtanMagnitude q11EdgeS001G006082P04AtanPositive q11EdgeS001G006082P04AtanValue
    q11EdgeS001G006082P04AtanMagnitude_exact q11EdgeS001G006082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P04AtanArgument = N3.frac (8276269887359430386011) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (8276269887359430386011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276269887359430386011 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P04AtanPositive.lo = N3.frac (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c43e6e10e40d8f7f
  have hBridge10 : q11EdgeS001G006082P04AtanPositive.hi = N3.frac (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a04ab1b220f0e231
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1672878106177 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2384903125338850945113162648307359833425856719746496896655283585377038100584216667105898530526588368685593174998635814996386554966244595510441063610710159012133972475904 rfl
  have hInt13 : (5532402278112792851649498998545961048812804901062279076978801763943016720949933359170081848991185963999087966275313759415897660020629894077194612079320414561389325316679 : Int) * 1099511627776 < ((1672878106177 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1251309586069216806000121804955720279510110396829661499865462441194594900793046327210234018321767079321373234371578619352231247104990399214325733394089840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P04AtanPositive.lo) = N3.frac (1672878106177) 1099511627776 := root129_rdn_cert (1672878106177 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1672878106179 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2384909500228108474194954370557814027353137602247303452556101324639214610044084417378474861386345138116382489389604867039011846778453054984509821567325729395861018902527 rfl
  have hInt17 : (5532402278116099973642972014009816635831132628833220539927811933622640920225859188804549813510711293595767580515004173416186737656883865994628788740619071720376928832953 : Int) * 1099511627776 ≤ (1672878106179 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1251303211179959276918330082705266085582829514328854943964644701932418391333178576937657687462010309890583919980609567309605955292781939740256975437474270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS001G006082P04AtanPositive.hi) = N3.frac (1672878106179) 1099511627776 := root129_rup_cert (1672878106179 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P04AtanValue.lo = N3.frac (1672878106177) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082P04AtanValue.hi = N3.frac (1672878106179) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672878106177 : Int) * 1099511627776 = (1672878106177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P04AtanPositive.lo) = q11EdgeS001G006082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672878106179 : Int) * 1099511627776 = (1672878106179 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P04AtanPositive.hi) = q11EdgeS001G006082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P04 : EV := ⟨⟨((-382614136705 : Rat) / 549755813888), ((-765228272117 : Rat) / 1099511627776)⟩, ⟨((1108085712331 : Rat) / 2199023255552), ((554042856947 : Rat) / 1099511627776)⟩, ⟨((1672878106177 : Rat) / 1099511627776), ((1672878106179 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082P04AtU_exact : edge q11EdgeS001G006082P04U q11EdgeS001G006082Y = q11EdgeS001G006082P04 := by
  refine q11Edge082_exact q11EdgeS001G006082P04U q11EdgeS001G006082Y q11EdgeS001G006082P04LogArgument q11EdgeS001G006082P04AtanArgument q11EdgeS001G006082P04LogValue q11EdgeS001G006082P04AtanValue q11EdgeS001G006082P04
    q11EdgeS001G006082P04LogArgument_exact q11EdgeS001G006082P04AtanArgument_exact q11EdgeS001G006082P04LogValue_exact q11EdgeS001G006082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P04U = N3.frac (8276269887359430386011) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (8276269887359430386011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8276269887359430386011 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P04LogValue.lo = N3.frac (1108085712331) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082P04LogValue.hi = N3.frac (554042856947) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1108085712331 : Int) * (2199023255552 : Int) = (1108085712331 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.lo) = N3.frac (1108085712331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554042856947 : Int) * (1099511627776 : Int) = (554042856947 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.hi) = N3.frac (554042856947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P04AtanValue.lo = N3.frac (1672878106177) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082P04AtanValue.hi = N3.frac (1672878106179) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1108085712331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090937543221 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1090937543221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8276269887359430386011 : Int) * (-1090937543221 : Int) * (11009113890461116484987534704640000 : Int) = (-9028893537949839388300816026281431 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9028893537949839388300816026281431) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1672878106177 : Int) * (8600870226922747253896511488 : Int) = (1067866305078541640588984375 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P04AtanValue.lo) = N3.frac (1067866305078541640588984375) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9028893537949839388300816026281431 : Int) * 8600870226922747253896511488 + (1067866305078541640588984375 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (-7662024667449306088346916026281431 : Int) * 11009113890461116484987534704640000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P04AtanValue.lo)) = N3.frac (-7662024667449306088346916026281431) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554042856947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545468770829 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545468770829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8276269887359430386011 : Int) * (-545468770829 : Int) * (5504556945230558242493767352320000 : Int) = (-4514446762507014777179013166473119 : Int) * 5006365377294567445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4514446762507014777179013166473119) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1672878106179 : Int) * (8600870226922747253896511488 : Int) = (1067866305079818322136953125 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P04AtanValue.hi) = N3.frac (1067866305079818322136953125) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504556945230558242493767352320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4514446762507014777179013166473119 : Int) * 8600870226922747253896511488 + (1067866305079818322136953125 : Int) * 5504556945230558242493767352320000) * (5504556945230558242493767352320000 : Int) = (-3831012327255931051011363166473119 : Int) * 5504556945230558242493767352320000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P04AtanValue.hi)) = N3.frac (-3831012327255931051011363166473119) (5504556945230558242493767352320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-765228273410 : Int) * 11009113890461116484987534704640000 ≤ (-7662024667449306088346916026281431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4556417387914462357843720529772544 rfl
  have hInt80 : (-7662024667449306088346916026281431 : Int) * 1099511627776 < ((-765228273410 : Int)+1) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6452696502546654127143814174867455 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P04AtanValue.lo))) = N3.frac (-765228273410) 1099511627776 := root129_rdn_cert (-765228273410 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504556945230558242493767352320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-765228272117 : Int)-1) * 5504556945230558242493767352320000 < (-3831012327255931051011363166473119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2825683788142028158564597976006655 rfl
  have hInt84 : (-3831012327255931051011363166473119 : Int) * 1099511627776 ≤ (-765228272117 : Int) * 5504556945230558242493767352320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2678873157088530083929169376313344 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P04AtanValue.hi))) = N3.frac (-765228272117) 1099511627776 := root129_rup_cert (-765228272117 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P04.g.lo = N3.frac (-382614136705) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-765228273410 : Int) * 549755813888 = (-382614136705 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P04AtanValue.lo))) = q11EdgeS001G006082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P04.g.hi = N3.frac (-765228272117) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-765228272117 : Int) * 1099511627776 = (-765228272117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P04AtanValue.hi))) = q11EdgeS001G006082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P04.l.lo = N3.frac (1108085712331) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1108085712331 : Int) * 2199023255552 = (1108085712331 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.lo) = q11EdgeS001G006082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P04.l.hi = N3.frac (554042856947) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554042856947 : Int) * 1099511627776 = (554042856947 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P04LogValue.hi) = q11EdgeS001G006082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P04.a.lo = N3.frac (1672878106177) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672878106177 : Int) * 1099511627776 = (1672878106177 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082P04AtanValue.lo = q11EdgeS001G006082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P04.a.hi = N3.frac (1672878106179) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672878106179 : Int) * 1099511627776 = (1672878106179 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082P04AtanValue.hi = q11EdgeS001G006082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P04_exact : edge (q11EdgeS001G006082X - pinnedEdge 4) q11EdgeS001G006082Y = q11EdgeS001G006082P04 := by
  rw [q11EdgeS001G006082P04U_exact]
  exact q11EdgeS001G006082P04AtU_exact

end Li2Lean.P0.Q11Data
end
