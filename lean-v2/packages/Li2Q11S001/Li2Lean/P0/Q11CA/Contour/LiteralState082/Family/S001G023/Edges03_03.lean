/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082P03U : Rat := ((139027989094366846311 : Rat) / 78310611333376101250)
def q11EdgeS001G023082P03LogArgument : Rat := ((19404825844854450232336289465683894308721 : Rat) / 6132551847407093474510352384650251562500)
def q11EdgeS001G023082P03AtanArgument : Rat := ((139027989094366846311 : Rat) / 8720326440625000000)
theorem q11EdgeS001G023082P03U_exact : q11EdgeS001G023082X - pinnedEdge 3 = q11EdgeS001G023082P03U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78310611333376101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (20 : Int) * 313242445333504405000) * (78310611333376101250 : Int) = (139027989094366846311 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 3) = N3.frac (139027989094366846311) (78310611333376101250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P03U = N3.frac (139027989094366846311) (78310611333376101250) := rfl
  have hInt9 : (78310611333376101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78310611333376101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139027989094366846311 : Int) * 78310611333376101250 = (139027989094366846311 : Int) * 78310611333376101250 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 3) = q11EdgeS001G023082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P03LogArgument_exact : q11EdgeS001G023082P03U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P03LogArgument := by
  have hBridge1 : q11EdgeS001G023082P03U = N3.frac (139027989094366846311) (78310611333376101250) := rfl
  have hInt2 : (78310611333376101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78310611333376101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6132551847407093474510352384650251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139027989094366846311 : Int) * (139027989094366846311 : Int) * (6132551847407093474510352384650251562500 : Int) = (19328781751623386750685898840683894308721 : Int) * 78310611333376101250 * 78310611333376101250 := rfl
  have hBridge6 : (q11EdgeS001G023082P03U * q11EdgeS001G023082P03U) = N3.frac (19328781751623386750685898840683894308721) (6132551847407093474510352384650251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03U ^ 2) = (q11EdgeS001G023082P03U * q11EdgeS001G023082P03U) := pow_two q11EdgeS001G023082P03U
  have hBridge8 : (q11EdgeS001G023082P03U ^ 2) = N3.frac (19328781751623386750685898840683894308721) (6132551847407093474510352384650251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (6132551847407093474510352384650251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6132551847407093474510352384650251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19328781751623386750685898840683894308721 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 6132551847407093474510352384650251562500) * (6132551847407093474510352384650251562500 : Int) = (19404825844854450232336289465683894308721 : Int) * 6132551847407093474510352384650251562500 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P03U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (19404825844854450232336289465683894308721) (6132551847407093474510352384650251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P03LogArgument = N3.frac (19404825844854450232336289465683894308721) (6132551847407093474510352384650251562500) := rfl
  have hInt23 : (6132551847407093474510352384650251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6132551847407093474510352384650251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19404825844854450232336289465683894308721 : Int) * 6132551847407093474510352384650251562500 = (19404825844854450232336289465683894308721 : Int) * 6132551847407093474510352384650251562500 := rfl
  have hBridge26 : ((q11EdgeS001G023082P03U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P03AtanArgument_exact : q11EdgeS001G023082P03U / q11EdgeS001G023082Y = q11EdgeS001G023082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P03U = N3.frac (139027989094366846311) (78310611333376101250) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (78310611333376101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8720326440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139027989094366846311 : Int) * 62648489066700881 * (8720326440625000000 : Int) = (139027989094366846311 : Int) * 78310611333376101250 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P03U / q11EdgeS001G023082Y) = N3.frac (139027989094366846311) (8720326440625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P03AtanArgument = N3.frac (139027989094366846311) (8720326440625000000) := rfl
  have hInt10 : (8720326440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8720326440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139027989094366846311 : Int) * 8720326440625000000 = (139027989094366846311 : Int) * 8720326440625000000 := rfl
  have hBridge13 : (q11EdgeS001G023082P03U / q11EdgeS001G023082Y) = q11EdgeS001G023082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P03LogK : Int := 2
def q11EdgeS001G023082P03LogDown : Rat := ((27180558587 : Rat) / 34359738368)
def q11EdgeS001G023082P03LogUp : Rat := ((869777874785 : Rat) / 1099511627776)
def q11EdgeS001G023082P03LogY : Rat := ((-7179179781 : Rat) / 61540296955)
theorem q11EdgeS001G023082P03LogK_exact : logRed q11EdgeS001G023082P03LogArgument = q11EdgeS001G023082P03LogK := by
  have hBridge1 : q11EdgeS001G023082P03LogArgument = N3.frac (19404825844854450232336289465683894308721) (6132551847407093474510352384650251562500) := rfl
  have hInt2 : (6132551847407093474510352384650251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-650374680687995869223512117205380758319 : Int) * 19404825844854450232336289465683894308721 + (2057937336149782718697226242963984539696 : Int) * 6132551847407093474510352384650251562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P03LogArgument.num = (19404825844854450232336289465683894308721 : Int) ∧ q11EdgeS001G023082P03LogArgument.den = (6132551847407093474510352384650251562500 : Nat) := N3.canonical hInt2 (-650374680687995869223512117205380758319) (2057937336149782718697226242963984539696) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19404825844854450232336289465683894308721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19404825844854450232336289465683894308721 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19404825844854450232336289465683894308721 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6132551847407093474510352384650251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6132551847407093474510352384650251562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6132551847407093474510352384650251562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6132551847407093474510352384650251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12265103694814186949020704769300503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19404825844854450232336289465683894308721 : Int) * 1 * (12265103694814186949020704769300503125000 : Int) = (19404825844854450232336289465683894308721 : Int) * 6132551847407093474510352384650251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P03LogArgument / pow2z (1 : Int)) = N3.frac (19404825844854450232336289465683894308721) (12265103694814186949020704769300503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12265103694814186949020704769300503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12265103694814186949020704769300503124999 rfl
  have hInt41 : (4 : Int) * 12265103694814186949020704769300503125000 < (19404825844854450232336289465683894308721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9154062755306602900926049319849670426162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G023082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19404825844854450232336289465683894308721 : Int) - (Nat.log2 6132551847407093474510352384650251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G023082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G023082P03LogDown_exact : rdn (q11EdgeS001G023082P03LogArgument / pow2z q11EdgeS001G023082P03LogK) = q11EdgeS001G023082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogArgument = N3.frac (19404825844854450232336289465683894308721) (6132551847407093474510352384650251562500) := rfl
  have hInt10 : (6132551847407093474510352384650251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19404825844854450232336289465683894308721 : Int) * 1 * (24530207389628373898041409538601006250000 : Int) = (19404825844854450232336289465683894308721 : Int) * 6132551847407093474510352384650251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P03LogArgument / pow2z q11EdgeS001G023082P03LogK) = N3.frac (19404825844854450232336289465683894308721) (24530207389628373898041409538601006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24530207389628373898041409538601006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869777874784 : Int) * 24530207389628373898041409538601006250000 ≤ (19404825844854450232336289465683894308721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23971716169459933337850695799667582634496 rfl
  have hInt18 : (19404825844854450232336289465683894308721 : Int) * 1099511627776 < ((869777874784 : Int)+1) * 24530207389628373898041409538601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558491220168440560190713738933423615503 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P03LogArgument / pow2z q11EdgeS001G023082P03LogK)) = N3.frac (869777874784) 1099511627776 := root129_rdn_cert (869777874784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P03LogDown = N3.frac (27180558587) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869777874784 : Int) * 34359738368 = (27180558587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P03LogArgument / pow2z q11EdgeS001G023082P03LogK)) = q11EdgeS001G023082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P03LogUp_exact : rup (q11EdgeS001G023082P03LogArgument / pow2z q11EdgeS001G023082P03LogK) = q11EdgeS001G023082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogArgument = N3.frac (19404825844854450232336289465683894308721) (6132551847407093474510352384650251562500) := rfl
  have hInt10 : (6132551847407093474510352384650251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19404825844854450232336289465683894308721 : Int) * 1 * (24530207389628373898041409538601006250000 : Int) = (19404825844854450232336289465683894308721 : Int) * 6132551847407093474510352384650251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P03LogArgument / pow2z q11EdgeS001G023082P03LogK) = N3.frac (19404825844854450232336289465683894308721) (24530207389628373898041409538601006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24530207389628373898041409538601006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869777874785 : Int)-1) * 24530207389628373898041409538601006250000 < (19404825844854450232336289465683894308721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23971716169459933337850695799667582634495 rfl
  have hInt18 : (19404825844854450232336289465683894308721 : Int) * 1099511627776 ≤ (869777874785 : Int) * 24530207389628373898041409538601006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558491220168440560190713738933423615504 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P03LogArgument / pow2z q11EdgeS001G023082P03LogK)) = N3.frac (869777874785) 1099511627776 := root129_rup_cert (869777874785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P03LogUp = N3.frac (869777874785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869777874785 : Int) * 1099511627776 = (869777874785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P03LogArgument / pow2z q11EdgeS001G023082P03LogK)) = q11EdgeS001G023082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P03LogY_exact : logCoordinate q11EdgeS001G023082P03LogDown = q11EdgeS001G023082P03LogY := by
  have hBridge1 : q11EdgeS001G023082P03LogDown = N3.frac (27180558587) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((27180558587 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-7179179781 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P03LogDown - (1 : Rat)) = N3.frac (-7179179781) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((27180558587 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (61540296955 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P03LogDown + (1 : Rat)) = N3.frac (61540296955) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7179179781 : Int) * 34359738368 * (61540296955 : Int) = (-7179179781 : Int) * 34359738368 * (61540296955 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P03LogDown - (1 : Rat)) / (q11EdgeS001G023082P03LogDown + (1 : Rat))) = N3.frac (-7179179781) (61540296955) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P03LogDown = ((q11EdgeS001G023082P03LogDown - (1 : Rat)) / (q11EdgeS001G023082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P03LogDown = N3.frac (-7179179781) (61540296955) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt23 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7179179781 : Int) * 61540296955 = (-7179179781 : Int) * 61540296955 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P03LogDown = q11EdgeS001G023082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P03LogH0 : Rat := ((60265455142203230624378050121002870660258429856042290301142604787078183645814259545555517069863170826940095932 : Rat) / 59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125)
def q11EdgeS001G023082P03LogH1 : Rat := ((15971062387546358383130772489849178188157829044063628817785163581158673857002156603734861 : Rat) / 47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375)
def q11EdgeS001G023082P03LogH2 : Rat := ((844742412234171265886236833832166027856354214446603833303249946592 : Rat) / 4182618465672160571063101468468524294996162665429981358294121203125)
def q11EdgeS001G023082P03LogH3 : Rat := ((159460998500344589258417052927090800507883847 : Rat) / 1104406808597162163007828039788366404515248125)
def q11EdgeS001G023082P03LogH4 : Rat := ((42123155243356677863924 : Rat) / 374933606781648644930475)
def q11EdgeS001G023082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P03LogP1 : Rat := ((51540622327919207961 : Rat) / 3787208149309582272025)
def q11EdgeS001G023082P03LogP2 : Rat := ((2656435749949203995645590433769565777521 : Rat) / 14342945566196911207893870646602161097600625)
def q11EdgeS001G023082P03LogP3 : Rat := ((136914351726514749463087042748251732747260395413577458044681 : Rat) / 54319720333404682741079239850240575259690424226363394263560015625)
def q11EdgeS001G023082P03LogP4 : Rat := ((7056650893608189856154161750305336782380026495509204889445759599117501268905441 : Rat) / 205720087514887633828352966402314262107344763879088433320388027424971089427132000390625)
def q11EdgeS001G023082P03LogP5 : Rat := ((363704178607433301369556519592332990357352693544443135641048675732908722497799578997186690123415801 : Rat) / 779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625)
def q11EdgeS001G023082P03LogP6 : Rat := ((18745539708691792357156003016184419216679572904809729474393768271766393172545333397039917769158817220689872803792391761 : Rat) / 2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625)
theorem q11EdgeS001G023082P03LogH6_exact : hsum (q11EdgeS001G023082P03LogY ^ 2) 6 0 = q11EdgeS001G023082P03LogH6 := by
  have hBridge1 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt2 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge6 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge8 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P03LogH5_exact : hsum (q11EdgeS001G023082P03LogY ^ 2) 5 1 = q11EdgeS001G023082P03LogH5 := by
  have hBridge1 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt2 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge6 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge8 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51540622327919207961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3787208149309582272025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH6)) = q11EdgeS001G023082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 5 0 q11EdgeS001G023082P03LogH6 q11EdgeS001G023082P03LogH5 q11EdgeS001G023082P03LogH6_exact hBridge32
theorem q11EdgeS001G023082P03LogH4_exact : hsum (q11EdgeS001G023082P03LogY ^ 2) 4 2 = q11EdgeS001G023082P03LogH4 := by
  have hBridge1 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt2 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge6 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge8 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogH4 = N3.frac (42123155243356677863924) (374933606781648644930475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41659289642405404992275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51540622327919207961 : Int) * (1 : Int) * (41659289642405404992275 : Int) = (51540622327919207961 : Int) * 3787208149309582272025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH5) = N3.frac (51540622327919207961) (41659289642405404992275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41659289642405404992275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (374933606781648644930475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41659289642405404992275 + (51540622327919207961 : Int) * 9) * (374933606781648644930475 : Int) = (42123155243356677863924 : Int) * 9 * 41659289642405404992275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH5)) = N3.frac (42123155243356677863924) (374933606781648644930475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (374933606781648644930475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (374933606781648644930475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42123155243356677863924 : Int) * 374933606781648644930475 = (42123155243356677863924 : Int) * 374933606781648644930475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH5)) = q11EdgeS001G023082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 4 1 q11EdgeS001G023082P03LogH5 q11EdgeS001G023082P03LogH4 q11EdgeS001G023082P03LogH5_exact hBridge32
theorem q11EdgeS001G023082P03LogH3_exact : hsum (q11EdgeS001G023082P03LogY ^ 2) 3 3 = q11EdgeS001G023082P03LogH3 := by
  have hBridge1 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt2 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge6 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge8 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogH3 = N3.frac (159460998500344589258417052927090800507883847) (1104406808597162163007828039788366404515248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P03LogH4 = N3.frac (42123155243356677863924) (374933606781648644930475) := rfl
  have hInt19 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (374933606781648644930475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157772401228166023286832577112623772073606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51540622327919207961 : Int) * (42123155243356677863924 : Int) * (157772401228166023286832577112623772073606875 : Int) = (241228181739795138797782259209575490610996 : Int) * 3787208149309582272025 * 374933606781648644930475 := rfl
  have hBridge23 : ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH4) = N3.frac (241228181739795138797782259209575490610996) (157772401228166023286832577112623772073606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157772401228166023286832577112623772073606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1104406808597162163007828039788366404515248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157772401228166023286832577112623772073606875 + (241228181739795138797782259209575490610996 : Int) * 7) * (1104406808597162163007828039788366404515248125 : Int) = (159460998500344589258417052927090800507883847 : Int) * 7 * 157772401228166023286832577112623772073606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH4)) = N3.frac (159460998500344589258417052927090800507883847) (1104406808597162163007828039788366404515248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1104406808597162163007828039788366404515248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1104406808597162163007828039788366404515248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159460998500344589258417052927090800507883847 : Int) * 1104406808597162163007828039788366404515248125 = (159460998500344589258417052927090800507883847 : Int) * 1104406808597162163007828039788366404515248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH4)) = q11EdgeS001G023082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 3 2 q11EdgeS001G023082P03LogH4 q11EdgeS001G023082P03LogH3 q11EdgeS001G023082P03LogH4_exact hBridge32
theorem q11EdgeS001G023082P03LogH2_exact : hsum (q11EdgeS001G023082P03LogY ^ 2) 2 4 = q11EdgeS001G023082P03LogH2 := by
  have hBridge1 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt2 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge6 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge8 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogH2 = N3.frac (844742412234171265886236833832166027856354214446603833303249946592) (4182618465672160571063101468468524294996162665429981358294121203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P03LogH3 = N3.frac (159460998500344589258417052927090800507883847) (1104406808597162163007828039788366404515248125) := rfl
  have hInt19 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1104406808597162163007828039788366404515248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4182618465672160571063101468468524294996162665429981358294121203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51540622327919207961 : Int) * (159460998500344589258417052927090800507883847 : Int) * (4182618465672160571063101468468524294996162665429981358294121203125 : Int) = (8218719099739151673616540138461168857121681360607561644425705967 : Int) * 3787208149309582272025 * 1104406808597162163007828039788366404515248125 := rfl
  have hBridge23 : ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH3) = N3.frac (8218719099739151673616540138461168857121681360607561644425705967) (4182618465672160571063101468468524294996162665429981358294121203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4182618465672160571063101468468524294996162665429981358294121203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4182618465672160571063101468468524294996162665429981358294121203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4182618465672160571063101468468524294996162665429981358294121203125 + (8218719099739151673616540138461168857121681360607561644425705967 : Int) * 5) * (4182618465672160571063101468468524294996162665429981358294121203125 : Int) = (844742412234171265886236833832166027856354214446603833303249946592 : Int) * 5 * 4182618465672160571063101468468524294996162665429981358294121203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH3)) = N3.frac (844742412234171265886236833832166027856354214446603833303249946592) (4182618465672160571063101468468524294996162665429981358294121203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4182618465672160571063101468468524294996162665429981358294121203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4182618465672160571063101468468524294996162665429981358294121203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (844742412234171265886236833832166027856354214446603833303249946592 : Int) * 4182618465672160571063101468468524294996162665429981358294121203125 = (844742412234171265886236833832166027856354214446603833303249946592 : Int) * 4182618465672160571063101468468524294996162665429981358294121203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH3)) = q11EdgeS001G023082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 2 3 q11EdgeS001G023082P03LogH3 q11EdgeS001G023082P03LogH2 q11EdgeS001G023082P03LogH3_exact hBridge32
theorem q11EdgeS001G023082P03LogH1_exact : hsum (q11EdgeS001G023082P03LogY ^ 2) 1 5 = q11EdgeS001G023082P03LogH1 := by
  have hBridge1 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt2 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge6 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge8 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogH1 = N3.frac (15971062387546358383130772489849178188157829044063628817785163581158673857002156603734861) (47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P03LogH2 = N3.frac (844742412234171265886236833832166027856354214446603833303249946592) (4182618465672160571063101468468524294996162665429981358294121203125) := rfl
  have hInt19 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4182618465672160571063101468468524294996162665429981358294121203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15840446738646347804783178412978198182265546818689809365669878111722773885889164030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51540622327919207961 : Int) * (844742412234171265886236833832166027856354214446603833303249946592 : Int) * (15840446738646347804783178412978198182265546818689809365669878111722773885889164030078125 : Int) = (43538549633336859449198025623660001964094075124606484038428489811966657037664191218912 : Int) * 3787208149309582272025 * 4182618465672160571063101468468524294996162665429981358294121203125 := rfl
  have hBridge23 : ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH2) = N3.frac (43538549633336859449198025623660001964094075124606484038428489811966657037664191218912) (15840446738646347804783178412978198182265546818689809365669878111722773885889164030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15840446738646347804783178412978198182265546818689809365669878111722773885889164030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15840446738646347804783178412978198182265546818689809365669878111722773885889164030078125 + (43538549633336859449198025623660001964094075124606484038428489811966657037664191218912 : Int) * 3) * (47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375 : Int) = (15971062387546358383130772489849178188157829044063628817785163581158673857002156603734861 : Int) * 3 * 15840446738646347804783178412978198182265546818689809365669878111722773885889164030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH2)) = N3.frac (15971062387546358383130772489849178188157829044063628817785163581158673857002156603734861) (47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15971062387546358383130772489849178188157829044063628817785163581158673857002156603734861 : Int) * 47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375 = (15971062387546358383130772489849178188157829044063628817785163581158673857002156603734861 : Int) * 47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH2)) = q11EdgeS001G023082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 1 4 q11EdgeS001G023082P03LogH2 q11EdgeS001G023082P03LogH1 q11EdgeS001G023082P03LogH2_exact hBridge32
theorem q11EdgeS001G023082P03LogH0_exact : hsum (q11EdgeS001G023082P03LogY ^ 2) 0 6 = q11EdgeS001G023082P03LogH0 := by
  have hBridge1 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt2 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge6 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge8 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P03LogH0 = N3.frac (60265455142203230624378050121002870660258429856042290301142604787078183645814259545555517069863170826940095932) (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P03LogH1 = N3.frac (15971062387546358383130772489849178188157829044063628817785163581158673857002156603734861) (47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375) := rfl
  have hInt19 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51540622327919207961 : Int) * (15971062387546358383130772489849178188157829044063628817785163581158673857002156603734861 : Int) * (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 : Int) = (274386164897387497773797930877803609454639322302725722212119641386757054358468293517055475463054451188142807 : Int) * 3787208149309582272025 * 47521340215939043414349535238934594546796640456069428097009634335168321657667492090234375 := rfl
  have hBridge23 : ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH1) = N3.frac (274386164897387497773797930877803609454639322302725722212119641386757054358468293517055475463054451188142807) (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 + (274386164897387497773797930877803609454639322302725722212119641386757054358468293517055475463054451188142807 : Int) * 1) * (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 : Int) = (60265455142203230624378050121002870660258429856042290301142604787078183645814259545555517069863170826940095932 : Int) * 1 * 59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH1)) = N3.frac (60265455142203230624378050121002870660258429856042290301142604787078183645814259545555517069863170826940095932) (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60265455142203230624378050121002870660258429856042290301142604787078183645814259545555517069863170826940095932 : Int) * 59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 = (60265455142203230624378050121002870660258429856042290301142604787078183645814259545555517069863170826940095932 : Int) * 59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P03LogY ^ 2) * q11EdgeS001G023082P03LogH1)) = q11EdgeS001G023082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 0 5 q11EdgeS001G023082P03LogH1 q11EdgeS001G023082P03LogH0 q11EdgeS001G023082P03LogH1_exact hBridge32
theorem q11EdgeS001G023082P03LogP0_exact : (q11EdgeS001G023082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P03LogP0 := by
  have hBridge1 : q11EdgeS001G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P03LogP1_exact : (q11EdgeS001G023082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P03LogP1 := by
  have hBridge1 : q11EdgeS001G023082P03LogP1 = N3.frac (51540622327919207961) (3787208149309582272025) := rfl
  have hBridge2 : q11EdgeS001G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt4 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge8 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge10 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51540622327919207961 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 1 * 3787208149309582272025 := rfl
  have hBridge15 : (q11EdgeS001G023082P03LogP0 * (q11EdgeS001G023082P03LogY ^ 2)) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51540622327919207961 : Int) * 3787208149309582272025 = (51540622327919207961 : Int) * 3787208149309582272025 := rfl
  have hBridge19 : (q11EdgeS001G023082P03LogP0 * (q11EdgeS001G023082P03LogY ^ 2)) = q11EdgeS001G023082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 0 q11EdgeS001G023082P03LogP0 q11EdgeS001G023082P03LogP1 q11EdgeS001G023082P03LogP0_exact hBridge19
theorem q11EdgeS001G023082P03LogP2_exact : (q11EdgeS001G023082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P03LogP2 := by
  have hBridge1 : q11EdgeS001G023082P03LogP2 = N3.frac (2656435749949203995645590433769565777521) (14342945566196911207893870646602161097600625) := rfl
  have hBridge2 : q11EdgeS001G023082P03LogP1 = N3.frac (51540622327919207961) (3787208149309582272025) := rfl
  have hBridge3 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt4 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge8 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge10 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge9.trans hBridge8
  have hInt11 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14342945566196911207893870646602161097600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51540622327919207961 : Int) * (51540622327919207961 : Int) * (14342945566196911207893870646602161097600625 : Int) = (2656435749949203995645590433769565777521 : Int) * 3787208149309582272025 * 3787208149309582272025 := rfl
  have hBridge15 : (q11EdgeS001G023082P03LogP1 * (q11EdgeS001G023082P03LogY ^ 2)) = N3.frac (2656435749949203995645590433769565777521) (14342945566196911207893870646602161097600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14342945566196911207893870646602161097600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14342945566196911207893870646602161097600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2656435749949203995645590433769565777521 : Int) * 14342945566196911207893870646602161097600625 = (2656435749949203995645590433769565777521 : Int) * 14342945566196911207893870646602161097600625 := rfl
  have hBridge19 : (q11EdgeS001G023082P03LogP1 * (q11EdgeS001G023082P03LogY ^ 2)) = q11EdgeS001G023082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 1 q11EdgeS001G023082P03LogP1 q11EdgeS001G023082P03LogP2 q11EdgeS001G023082P03LogP1_exact hBridge19
theorem q11EdgeS001G023082P03LogP3_exact : (q11EdgeS001G023082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P03LogP3 := by
  have hBridge1 : q11EdgeS001G023082P03LogP3 = N3.frac (136914351726514749463087042748251732747260395413577458044681) (54319720333404682741079239850240575259690424226363394263560015625) := rfl
  have hBridge2 : q11EdgeS001G023082P03LogP2 = N3.frac (2656435749949203995645590433769565777521) (14342945566196911207893870646602161097600625) := rfl
  have hBridge3 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt4 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge8 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge10 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge9.trans hBridge8
  have hInt11 : (14342945566196911207893870646602161097600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54319720333404682741079239850240575259690424226363394263560015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2656435749949203995645590433769565777521 : Int) * (51540622327919207961 : Int) * (54319720333404682741079239850240575259690424226363394263560015625 : Int) = (136914351726514749463087042748251732747260395413577458044681 : Int) * 14342945566196911207893870646602161097600625 * 3787208149309582272025 := rfl
  have hBridge15 : (q11EdgeS001G023082P03LogP2 * (q11EdgeS001G023082P03LogY ^ 2)) = N3.frac (136914351726514749463087042748251732747260395413577458044681) (54319720333404682741079239850240575259690424226363394263560015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54319720333404682741079239850240575259690424226363394263560015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54319720333404682741079239850240575259690424226363394263560015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136914351726514749463087042748251732747260395413577458044681 : Int) * 54319720333404682741079239850240575259690424226363394263560015625 = (136914351726514749463087042748251732747260395413577458044681 : Int) * 54319720333404682741079239850240575259690424226363394263560015625 := rfl
  have hBridge19 : (q11EdgeS001G023082P03LogP2 * (q11EdgeS001G023082P03LogY ^ 2)) = q11EdgeS001G023082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 2 q11EdgeS001G023082P03LogP2 q11EdgeS001G023082P03LogP3 q11EdgeS001G023082P03LogP2_exact hBridge19
theorem q11EdgeS001G023082P03LogP4_exact : (q11EdgeS001G023082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P03LogP4 := by
  have hBridge1 : q11EdgeS001G023082P03LogP4 = N3.frac (7056650893608189856154161750305336782380026495509204889445759599117501268905441) (205720087514887633828352966402314262107344763879088433320388027424971089427132000390625) := rfl
  have hBridge2 : q11EdgeS001G023082P03LogP3 = N3.frac (136914351726514749463087042748251732747260395413577458044681) (54319720333404682741079239850240575259690424226363394263560015625) := rfl
  have hBridge3 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt4 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge8 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge10 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge9.trans hBridge8
  have hInt11 : (54319720333404682741079239850240575259690424226363394263560015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205720087514887633828352966402314262107344763879088433320388027424971089427132000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136914351726514749463087042748251732747260395413577458044681 : Int) * (51540622327919207961 : Int) * (205720087514887633828352966402314262107344763879088433320388027424971089427132000390625 : Int) = (7056650893608189856154161750305336782380026495509204889445759599117501268905441 : Int) * 54319720333404682741079239850240575259690424226363394263560015625 * 3787208149309582272025 := rfl
  have hBridge15 : (q11EdgeS001G023082P03LogP3 * (q11EdgeS001G023082P03LogY ^ 2)) = N3.frac (7056650893608189856154161750305336782380026495509204889445759599117501268905441) (205720087514887633828352966402314262107344763879088433320388027424971089427132000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (205720087514887633828352966402314262107344763879088433320388027424971089427132000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (205720087514887633828352966402314262107344763879088433320388027424971089427132000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7056650893608189856154161750305336782380026495509204889445759599117501268905441 : Int) * 205720087514887633828352966402314262107344763879088433320388027424971089427132000390625 = (7056650893608189856154161750305336782380026495509204889445759599117501268905441 : Int) * 205720087514887633828352966402314262107344763879088433320388027424971089427132000390625 := rfl
  have hBridge19 : (q11EdgeS001G023082P03LogP3 * (q11EdgeS001G023082P03LogY ^ 2)) = q11EdgeS001G023082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 3 q11EdgeS001G023082P03LogP3 q11EdgeS001G023082P03LogP4 q11EdgeS001G023082P03LogP3_exact hBridge19
theorem q11EdgeS001G023082P03LogP5_exact : (q11EdgeS001G023082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P03LogP5 := by
  have hBridge1 : q11EdgeS001G023082P03LogP5 = N3.frac (363704178607433301369556519592332990357352693544443135641048675732908722497799578997186690123415801) (779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625) := rfl
  have hBridge2 : q11EdgeS001G023082P03LogP4 = N3.frac (7056650893608189856154161750305336782380026495509204889445759599117501268905441) (205720087514887633828352966402314262107344763879088433320388027424971089427132000390625) := rfl
  have hBridge3 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt4 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge8 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge10 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge9.trans hBridge8
  have hInt11 : (205720087514887633828352966402314262107344763879088433320388027424971089427132000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7056650893608189856154161750305336782380026495509204889445759599117501268905441 : Int) * (51540622327919207961 : Int) * (779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625 : Int) = (363704178607433301369556519592332990357352693544443135641048675732908722497799578997186690123415801 : Int) * 205720087514887633828352966402314262107344763879088433320388027424971089427132000390625 * 3787208149309582272025 := rfl
  have hBridge15 : (q11EdgeS001G023082P03LogP4 * (q11EdgeS001G023082P03LogY ^ 2)) = N3.frac (363704178607433301369556519592332990357352693544443135641048675732908722497799578997186690123415801) (779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363704178607433301369556519592332990357352693544443135641048675732908722497799578997186690123415801 : Int) * 779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625 = (363704178607433301369556519592332990357352693544443135641048675732908722497799578997186690123415801 : Int) * 779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625 := rfl
  have hBridge19 : (q11EdgeS001G023082P03LogP4 * (q11EdgeS001G023082P03LogY ^ 2)) = q11EdgeS001G023082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 4 q11EdgeS001G023082P03LogP4 q11EdgeS001G023082P03LogP5 q11EdgeS001G023082P03LogP4_exact hBridge19
theorem q11EdgeS001G023082P03LogP6_exact : (q11EdgeS001G023082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P03LogP6 := by
  have hBridge1 : q11EdgeS001G023082P03LogP6 = N3.frac (18745539708691792357156003016184419216679572904809729474393768271766393172545333397039917769158817220689872803792391761) (2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625) := rfl
  have hBridge2 : q11EdgeS001G023082P03LogP5 = N3.frac (363704178607433301369556519592332990357352693544443135641048675732908722497799578997186690123415801) (779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625) := rfl
  have hBridge3 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hInt4 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge8 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge10 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge9.trans hBridge8
  have hInt11 : (779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (363704178607433301369556519592332990357352693544443135641048675732908722497799578997186690123415801 : Int) * (51540622327919207961 : Int) * (2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625 : Int) = (18745539708691792357156003016184419216679572904809729474393768271766393172545333397039917769158817220689872803792391761 : Int) * 779104791913062897748107171300325546114334941996617721804292014879109436252672613662837163563637875009765625 * 3787208149309582272025 := rfl
  have hBridge15 : (q11EdgeS001G023082P03LogP5 * (q11EdgeS001G023082P03LogY ^ 2)) = N3.frac (18745539708691792357156003016184419216679572904809729474393768271766393172545333397039917769158817220689872803792391761) (2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18745539708691792357156003016184419216679572904809729474393768271766393172545333397039917769158817220689872803792391761 : Int) * 2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625 = (18745539708691792357156003016184419216679572904809729474393768271766393172545333397039917769158817220689872803792391761 : Int) * 2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625 := rfl
  have hBridge19 : (q11EdgeS001G023082P03LogP5 * (q11EdgeS001G023082P03LogY ^ 2)) = q11EdgeS001G023082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03LogY ^ 2) 5 q11EdgeS001G023082P03LogP5 q11EdgeS001G023082P03LogP6 q11EdgeS001G023082P03LogP5_exact hBridge19
def q11EdgeS001G023082P03LogPositive : QI := ⟨((316634840239 : Rat) / 274877906944), ((1266539360961 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P03LogPositive_exact : logPos q11EdgeS001G023082P03LogArgument q11EdgeS001G023082P03LogK = q11EdgeS001G023082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P03LogArgument q11EdgeS001G023082P03LogK q11EdgeS001G023082P03LogDown q11EdgeS001G023082P03LogUp q11EdgeS001G023082P03LogY q11EdgeS001G023082P03LogH0 q11EdgeS001G023082P03LogP6 q11EdgeS001G023082P03LogPositive
    q11EdgeS001G023082P03LogDown_exact q11EdgeS001G023082P03LogUp_exact q11EdgeS001G023082P03LogY_exact q11EdgeS001G023082P03LogH0_exact q11EdgeS001G023082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P03LogDown = N3.frac (27180558587) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G023082P03LogUp = N3.frac (869777874785) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P03LogY = N3.frac (-7179179781) (61540296955) := rfl
  have hBridge7 : q11EdgeS001G023082P03LogH0 = N3.frac (60265455142203230624378050121002870660258429856042290301142604787078183645814259545555517069863170826940095932) (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125) := rfl
  have hBridge8 : q11EdgeS001G023082P03LogP6 = N3.frac (18745539708691792357156003016184419216679572904809729474393768271766393172545333397039917769158817220689872803792391761) (2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (27180558587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27180558586 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (61540296955 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61540296954 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7179179781 : Int) * 1 < (0 : Int) * 61540296955 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7179179780 rfl
  have hBridge16 : q11EdgeS001G023082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082P03LogY) = N3.frac (7179179781) (61540296955) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7179179781) (61540296955))
  have hInt18 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7179179781 : Int) * (60265455142203230624378050121002870660258429856042290301142604787078183645814259545555517069863170826940095932 : Int) * (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 : Int) = (-432656537049667913091414903128908412487085439857305551210895389485065506096234597410938416560962040437317386813214750892 : Int) * 61540296955 * 59991068977305843126604252190125067050803790533739564578930485145691426591455791252038461594400116375751953125 := rfl
  have hBridge22 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0) = N3.frac (-432656537049667913091414903128908412487085439857305551210895389485065506096234597410938416560962040437317386813214750892) (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-432656537049667913091414903128908412487085439857305551210895389485065506096234597410938416560962040437317386813214750892 : Int) * (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 : Int) = (-865313074099335826182829806257816824974170879714611102421790778970131012192469194821876833121924080874634773626429501784 : Int) * 1 * 3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) = N3.frac (-865313074099335826182829806257816824974170879714611102421790778970131012192469194821876833121924080874634773626429501784) (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181582770537221445105502076560063875888657397353564659870107249170131686979875179074252285061659085643549071334406046149310395605311279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7179179781 : Int) * (18745539708691792357156003016184419216679572904809729474393768271766393172545333397039917769158817220689872803792391761 : Int) * (181582770537221445105502076560063875888657397353564659870107249170131686979875179074252285061659085643549071334406046149310395605311279296875 : Int) = (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341 : Int) * 61540296955 * 2950632017099298137527196086635521108831435234233257688220189206107344611201757550476744934024491426725665388599944336250244140625 := rfl
  have hBridge32 : ((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) = N3.frac (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341) (181582770537221445105502076560063875888657397353564659870107249170131686979875179074252285061659085643549071334406046149310395605311279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (61540296955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7179179781 : Int) * (-7179179781 : Int) * (3787208149309582272025 : Int) = (51540622327919207961 : Int) * 61540296955 * 61540296955 := rfl
  have hBridge37 : (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) = N3.frac (51540622327919207961) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082P03LogY ^ 2) = (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogY) := pow_two q11EdgeS001G023082P03LogY
  have hBridge39 : (q11EdgeS001G023082P03LogY ^ 2) = N3.frac (51540622327919207961) (3787208149309582272025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3787208149309582272025 - (51540622327919207961 : Int) * 1) * (3787208149309582272025 : Int) = (3735667526981663064064 : Int) * 1 * 3787208149309582272025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2)) = N3.frac (3735667526981663064064) (3787208149309582272025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (181582770537221445105502076560063875888657397353564659870107249170131686979875179074252285061659085643549071334406046149310395605311279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3787208149309582272025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (179111586322215387115914611753068921779405477114409250376913181125900926665924260140228924615584082980575024164080234676857130188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3735667526981663064064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341 : Int) * 3787208149309582272025 * (179111586322215387115914611753068921779405477114409250376913181125900926665924260140228924615584082980575024164080234676857130188800000000000 : Int) = (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341 : Int) * 181582770537221445105502076560063875888657397353564659870107249170131686979875179074252285061659085643549071334406046149310395605311279296875 * (3735667526981663064064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))) = N3.frac (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341) (179111586322215387115914611753068921779405477114409250376913181125900926665924260140228924615584082980575024164080234676857130188800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (179111586322215387115914611753068921779405477114409250376913181125900926665924260140228924615584082980575024164080234676857130188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341 : Int) * (89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000 : Int) = (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341 : Int) * 1 * 179111586322215387115914611753068921779405477114409250376913181125900926665924260140228924615584082980575024164080234676857130188800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2)))) = N3.frac (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341) (89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G023082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G023082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G023082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869777874785 : Int) * 34359738368 - (27180558587 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS001G023082P03LogUp - q11EdgeS001G023082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869777874784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27180558587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (869777874784 : Int) = (1 : Int) * 1099511627776 * (27180558587 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082P03LogUp - q11EdgeS001G023082P03LogDown) / q11EdgeS001G023082P03LogDown) = N3.frac (1) (869777874784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (197022744954436925827506072928375813957346024825850175414604499238491019332516686154251817077142491278632526580488258144542843207680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-865313074099335826182829806257816824974170879714611102421790778970131012192469194821876833121924080874634773626429501784 : Int) * 89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000 - (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341 : Int) * 3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375) * (197022744954436925827506072928375813957346024825850175414604499238491019332516686154251817077142491278632526580488258144542843207680000000000 : Int) = (-46178885022947019686889987615577711519246615494344199414697368619323798971052476649726361614883960682696938977033816656176809690448650438267 : Int) * 3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 * 89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) = N3.frac (-46178885022947019686889987615577711519246615494344199414697368619323798971052476649726361614883960682696938977033816656176809690448650438267) (197022744954436925827506072928375813957346024825850175414604499238491019332516686154251817077142491278632526580488258144542843207680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (197022744954436925827506072928375813957346024825850175414604499238491019332516686154251817077142491278632526580488258144542843207680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9620251218478365518921194967205850290886036368449715596416235314379444303345541316125577005719848206964478836937903229714006016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-46178885022947019686889987615577711519246615494344199414697368619323798971052476649726361614883960682696938977033816656176809690448650438267 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 197022744954436925827506072928375813957346024825850175414604499238491019332516686154251817077142491278632526580488258144542843207680000000000) * (9620251218478365518921194967205850290886036368449715596416235314379444303345541316125577005719848206964478836937903229714006016000000000000000000000 : Int) = (11081671646472230045650279987781479339886883991277469491702675309123509824893591765842118735098944672852079824632391102018112692875257204414433045969 : Int) * 197022744954436925827506072928375813957346024825850175414604499238491019332516686154251817077142491278632526580488258144542843207680000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) + ((q11EdgeS001G023082P03LogK : Rat) * L2.lo)) = N3.frac (11081671646472230045650279987781479339886883991277469491702675309123509824893591765842118735098944672852079824632391102018112692875257204414433045969) (9620251218478365518921194967205850290886036368449715596416235314379444303345541316125577005719848206964478836937903229714006016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (985113724772184629137530364641879069786730124129250877073022496192455096662583430771259085385712456393162632902441290722714216038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-865313074099335826182829806257816824974170879714611102421790778970131012192469194821876833121924080874634773626429501784 : Int) * 89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000 + (134577599660572745651144707516566198207613847753925447494647498409064603019633901829933022898247605968651349704448119052202184341 : Int) * 3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375) * (985113724772184629137530364641879069786730124129250877073022496192455096662583430771259085385712456393162632902441290722714216038400000000000 : Int) = (-230894425111774391241917337673563374030868621111153492422900483251736749890262961982199862234161276909723247553858753587386189833094804135833 : Int) * 3691868199511289741867871340546005744895751340885950750819781592168066831235772859404938175600745926850333556733740234375 * 89555793161107693557957305876534460889702738557204625188456590562950463332962130070114462307792041490287512082040117338428565094400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) = N3.frac (-230894425111774391241917337673563374030868621111153492422900483251736749890262961982199862234161276909723247553858753587386189833094804135833) (985113724772184629137530364641879069786730124129250877073022496192455096662583430771259085385712456393162632902441290722714216038400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (985113724772184629137530364641879069786730124129250877073022496192455096662583430771259085385712456393162632902441290722714216038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869777874784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (140730532110312089876790052091697009969532874875607268153288928027493585237511918681608440769387493770451804700348755817530602291200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-230894425111774391241917337673563374030868621111153492422900483251736749890262961982199862234161276909723247553858753587386189833094804135833 : Int) * 869777874784 + (1 : Int) * 985113724772184629137530364641879069786730124129250877073022496192455096662583430771259085385712456393162632902441290722714216038400000000000) * (140730532110312089876790052091697009969532874875607268153288928027493585237511918681608440769387493770451804700348755817530602291200000000000 : Int) = (-32984917872948826777640809538834535174197754307126464520226055707996702972810783785460184444712543482153248539234644482760651865070686305119 : Int) * 985113724772184629137530364641879069786730124129250877073022496192455096662583430771259085385712456393162632902441290722714216038400000000000 * 869777874784 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) + ((q11EdgeS001G023082P03LogUp - q11EdgeS001G023082P03LogDown) / q11EdgeS001G023082P03LogDown)) = N3.frac (-32984917872948826777640809538834535174197754307126464520226055707996702972810783785460184444712543482153248539234644482760651865070686305119) (140730532110312089876790052091697009969532874875607268153288928027493585237511918681608440769387493770451804700348755817530602291200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (140730532110312089876790052091697009969532874875607268153288928027493585237511918681608440769387493770451804700348755817530602291200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1374321602639766502703027852457978612983719481207102228059462187768492043335077330875082429388549743852068405276843318530572288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32984917872948826777640809538834535174197754307126464520226055707996702972810783785460184444712543482153248539234644482760651865070686305119 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 140730532110312089876790052091697009969532874875607268153288928027493585237511918681608440769387493770451804700348755817530602291200000000000) * (1374321602639766502703027852457978612983719481207102228059462187768492043335077330875082429388549743852068405276843318530572288000000000000000000000 : Int) = (1583095949501743397973665136027364209039537916793990484823984186723141715776836967864157904058160017299117532538580978879744071446679224845124682393 : Int) * 140730532110312089876790052091697009969532874875607268153288928027493585237511918681608440769387493770451804700348755817530602291200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) + ((q11EdgeS001G023082P03LogUp - q11EdgeS001G023082P03LogDown) / q11EdgeS001G023082P03LogDown)) + ((q11EdgeS001G023082P03LogK : Rat) * L2.hi)) = N3.frac (1583095949501743397973665136027364209039537916793990484823984186723141715776836967864157904058160017299117532538580978879744071446679224845124682393) (1374321602639766502703027852457978612983719481207102228059462187768492043335077330875082429388549743852068405276843318530572288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9620251218478365518921194967205850290886036368449715596416235314379444303345541316125577005719848206964478836937903229714006016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266539360956 : Int) * 9620251218478365518921194967205850290886036368449715596416235314379444303345541316125577005719848206964478836937903229714006016000000000000000000000 ≤ (11081671646472230045650279987781479339886883991277469491702675309123509824893591765842118735098944672852079824632391102018112692875257204414433045969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4058262427838537506990735660934567841888514591222776090933125737425297074714727178122296853240629721730876978447915431301295244384451281541025234944 rfl
  have hInt115 : (11081671646472230045650279987781479339886883991277469491702675309123509824893591765842118735098944672852079824632391102018112692875257204414433045969 : Int) * 1099511627776 < ((1266539360956 : Int)+1) * 9620251218478365518921194967205850290886036368449715596416235314379444303345541316125577005719848206964478836937903229714006016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5561988790639828011930459306271282448997521777226939505483109576954147228630814138003280152479218485233601858489987798412710771615548718458974765055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) + ((q11EdgeS001G023082P03LogK : Rat) * L2.lo))) = N3.frac (1266539360956) 1099511627776 := root129_rdn_cert (1266539360956 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1374321602639766502703027852457978612983719481207102228059462187768492043335077330875082429388549743852068405276843318530572288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266539360961 : Int)-1) * 1374321602639766502703027852457978612983719481207102228059462187768492043335077330875082429388549743852068405276843318530572288000000000000000000000 < (1583095949501743397973665136027364209039537916793990484823984186723141715776836967864157904058160017299117532538580978879744071446679224845124682393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361264238778924784978285818117837825086539883650857812055634374066085094183081433385840676462630496296389071502129084018841219184941035602436947967 rfl
  have hInt119 : (1583095949501743397973665136027364209039537916793990484823984186723141715776836967864157904058160017299117532538580978879744071446679224845124682393 : Int) * 1099511627776 ≤ (1266539360961 : Int) * 1374321602639766502703027852457978612983719481207102228059462187768492043335077330875082429388549743852068405276843318530572288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13057363860841717724742034340140787897179597556244416003827813702406949151995897489241752925919247555679333774714234511731068815058964397563052032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) + ((q11EdgeS001G023082P03LogUp - q11EdgeS001G023082P03LogDown) / q11EdgeS001G023082P03LogDown)) + ((q11EdgeS001G023082P03LogK : Rat) * L2.hi))) = N3.frac (1266539360961) 1099511627776 := root129_rup_cert (1266539360961 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082P03LogPositive.lo = N3.frac (316634840239) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G023082P03LogPositive.hi = N3.frac (1266539360961) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266539360956 : Int) * 274877906944 = (316634840239 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) + ((q11EdgeS001G023082P03LogK : Rat) * L2.lo))) = q11EdgeS001G023082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266539360961 : Int) * 1099511627776 = (1266539360961 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082P03LogY * q11EdgeS001G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P03LogY) * q11EdgeS001G023082P03LogP6) / ((1 : Rat) - (q11EdgeS001G023082P03LogY ^ 2))))) + ((q11EdgeS001G023082P03LogUp - q11EdgeS001G023082P03LogDown) / q11EdgeS001G023082P03LogDown)) + ((q11EdgeS001G023082P03LogK : Rat) * L2.hi))) = q11EdgeS001G023082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082P03LogValue : QI := ⟨((316634840239 : Rat) / 274877906944), ((1266539360961 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P03LogValue_exact : logI q11EdgeS001G023082P03LogArgument = q11EdgeS001G023082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P03LogArgument q11EdgeS001G023082P03LogK q11EdgeS001G023082P03LogPositive q11EdgeS001G023082P03LogValue q11EdgeS001G023082P03LogK_exact q11EdgeS001G023082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P03LogArgument = N3.frac (19404825844854450232336289465683894308721) (6132551847407093474510352384650251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6132551847407093474510352384650251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6132551847407093474510352384650251562499 rfl
  have hInt7 : (0 : Int) * 6132551847407093474510352384650251562500 < (19404825844854450232336289465683894308721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19404825844854450232336289465683894308720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P03LogPositive.lo = N3.frac (316634840239) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G023082P03LogPositive.hi = N3.frac (1266539360961) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G023082P03LogValue.lo = N3.frac (316634840239) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G023082P03LogValue.hi = N3.frac (1266539360961) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316634840239 : Int) * 274877906944 = (316634840239 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G023082P03LogPositive.lo = q11EdgeS001G023082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1266539360961 : Int) * 1099511627776 = (1266539360961 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G023082P03LogPositive.hi = q11EdgeS001G023082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P03AtanMagnitude : Rat := ((139027989094366846311 : Rat) / 8720326440625000000)
def q11EdgeS001G023082P03AtanReduced : Rat := ((8720326440625000000 : Rat) / 139027989094366846311)
def q11EdgeS001G023082P03AtanRatio : Rat := ((8720326440625000000 : Rat) / 139027989094366846311)
def q11EdgeS001G023082P03AtanDown : Rat := ((34482626059 : Rat) / 549755813888)
def q11EdgeS001G023082P03AtanUp : Rat := ((68965252119 : Rat) / 1099511627776)
def q11EdgeS001G023082P03AtanIndex : Nat := 0
theorem q11EdgeS001G023082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P03AtanArgument = q11EdgeS001G023082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P03AtanArgument = N3.frac (139027989094366846311) (8720326440625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8720326440625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8720326440624999999 rfl
  have hInt5 : (0 : Int) * 8720326440625000000 ≤ (139027989094366846311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139027989094366846311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P03AtanMagnitude = N3.frac (139027989094366846311) (8720326440625000000) := rfl
  have hInt8 : (8720326440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8720326440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139027989094366846311 : Int) * 8720326440625000000 = (139027989094366846311 : Int) * 8720326440625000000 := rfl
  have hBridge11 : q11EdgeS001G023082P03AtanArgument = q11EdgeS001G023082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P03AtanMagnitude = q11EdgeS001G023082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P03AtanMagnitude = N3.frac (139027989094366846311) (8720326440625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8720326440625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8720326440624999999 rfl
  have hInt5 : (1 : Int) * 8720326440625000000 < (139027989094366846311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130307662653741846310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8720326440625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8720326440625000000 * (139027989094366846311 : Int) = (8720326440625000000 : Int) * 1 * (139027989094366846311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P03AtanMagnitude) = N3.frac (8720326440625000000) (139027989094366846311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P03AtanReduced = N3.frac (8720326440625000000) (139027989094366846311) := rfl
  have hInt14 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8720326440625000000 : Int) * 139027989094366846311 = (8720326440625000000 : Int) * 139027989094366846311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P03AtanMagnitude) = q11EdgeS001G023082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P03AtanIndex_exact : atIdx q11EdgeS001G023082P03AtanReduced = q11EdgeS001G023082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P03AtanReduced = N3.frac (8720326440625000000) (139027989094366846311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139027989094366846311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139027989094366846310 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8720326440625000000 : Int) * 8 < (1 : Int) * 139027989094366846311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69265377569366846310 rfl
  have hBridge13 : q11EdgeS001G023082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P03AtanIndex]
theorem q11EdgeS001G023082P03AtanRatio_exact : (q11EdgeS001G023082P03AtanReduced - (q11EdgeS001G023082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P03AtanReduced * ((q11EdgeS001G023082P03AtanIndex : Rat) / 4)) = q11EdgeS001G023082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P03AtanReduced = N3.frac (8720326440625000000) (139027989094366846311) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8720326440625000000 : Int) * 1 - (0 : Int) * 139027989094366846311) * (139027989094366846311 : Int) = (8720326440625000000 : Int) * 139027989094366846311 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P03AtanReduced - ((q11EdgeS001G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8720326440625000000) (139027989094366846311) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8720326440625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139027989094366846311 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P03AtanReduced * ((q11EdgeS001G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P03AtanReduced * ((q11EdgeS001G023082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8720326440625000000 : Int) * 1 * (139027989094366846311 : Int) = (8720326440625000000 : Int) * 139027989094366846311 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P03AtanReduced - ((q11EdgeS001G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P03AtanReduced * ((q11EdgeS001G023082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8720326440625000000) (139027989094366846311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P03AtanRatio = N3.frac (8720326440625000000) (139027989094366846311) := rfl
  have hInt35 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139027989094366846311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8720326440625000000 : Int) * 139027989094366846311 = (8720326440625000000 : Int) * 139027989094366846311 := rfl
  have hBridge38 : ((q11EdgeS001G023082P03AtanReduced - ((q11EdgeS001G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P03AtanReduced * ((q11EdgeS001G023082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P03AtanDown_exact : rdn q11EdgeS001G023082P03AtanRatio = q11EdgeS001G023082P03AtanDown := by
  have hBridge1 : q11EdgeS001G023082P03AtanRatio = N3.frac (8720326440625000000) (139027989094366846311) := rfl
  have hInt2 : 0 < (139027989094366846311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68965252118 : Int) * 139027989094366846311 ≤ (8720326440625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118121915381326763302 rfl
  have hInt4 : (8720326440625000000 : Int) * 1099511627776 < ((68965252118 : Int)+1) * 139027989094366846311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20906073713040083008 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P03AtanRatio) = N3.frac (68965252118) 1099511627776 := root129_rdn_cert (68965252118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68965252118 : Int) * 549755813888 = (34482626059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P03AtanRatio) = q11EdgeS001G023082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P03AtanUp_exact : rup q11EdgeS001G023082P03AtanRatio = q11EdgeS001G023082P03AtanUp := by
  have hBridge1 : q11EdgeS001G023082P03AtanRatio = N3.frac (8720326440625000000) (139027989094366846311) := rfl
  have hInt2 : 0 < (139027989094366846311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68965252119 : Int)-1) * 139027989094366846311 < (8720326440625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118121915381326763301 rfl
  have hInt4 : (8720326440625000000 : Int) * 1099511627776 ≤ (68965252119 : Int) * 139027989094366846311 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20906073713040083009 rfl
  have hBridge5 : (rup q11EdgeS001G023082P03AtanRatio) = N3.frac (68965252119) 1099511627776 := root129_rup_cert (68965252119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P03AtanUp = N3.frac (68965252119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68965252119 : Int) * 1099511627776 = (68965252119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P03AtanRatio) = q11EdgeS001G023082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P03AtanH0 : Rat := ((1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G023082P03AtanH1 : Rat := ((1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G023082P03AtanH2 : Rat := ((2725434521103558996574452732906716082820266915612543231003112206761673931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G023082P03AtanH3 : Rat := ((9015459058235659117789611401095566758201943403279 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G023082P03AtanH4 : Rat := ((3313844540440906797598655 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G023082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P03AtanP1 : Rat := ((1189051499924825871481 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G023082P03AtanP2 : Rat := ((1413843469473478179452231692598591129133361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G023082P03AtanP3 : Rat := ((1681132698036358988814997170507809469701945206471695395095577641 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G023082P03AtanP4 : Rat := ((1998953356172802024689277138528067130852927075104439851505890017230776064126923156321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G023082P03AtanP5 : Rat := ((2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G023082P03AtanP6 : Rat := ((2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G023082P03AtanH6_exact : hsum (-q11EdgeS001G023082P03AtanDown ^ 2) 6 0 = q11EdgeS001G023082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge8 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (-1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P03AtanH5_exact : hsum (-q11EdgeS001G023082P03AtanDown ^ 2) 5 1 = q11EdgeS001G023082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge8 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (-1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1189051499924825871481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH6)) = q11EdgeS001G023082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P03AtanDown ^ 2) 5 0 q11EdgeS001G023082P03AtanH6 q11EdgeS001G023082P03AtanH5 q11EdgeS001G023082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f729951a28a947e7 : q11EdgeS001G023082P03AtanH4 = N3.frac (3313844540440906797598655) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanH4_exact : hsum (-q11EdgeS001G023082P03AtanDown ^ 2) 4 2 = q11EdgeS001G023082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge8 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (-1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P03AtanH4 = N3.frac (3313844540440906797598655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f729951a28a947e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1189051499924825871481 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1189051499924825871481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH5) = N3.frac (-1189051499924825871481) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1189051499924825871481 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313844540440906797598655 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH5)) = N3.frac (3313844540440906797598655) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313844540440906797598655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313844540440906797598655 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH5)) = q11EdgeS001G023082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P03AtanDown ^ 2) 4 1 q11EdgeS001G023082P03AtanH5 q11EdgeS001G023082P03AtanH4 q11EdgeS001G023082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc5a278e346f6023 : q11EdgeS001G023082P03AtanH3 = N3.frac (9015459058235659117789611401095566758201943403279) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanH3_exact : hsum (-q11EdgeS001G023082P03AtanDown ^ 2) 3 3 = q11EdgeS001G023082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge8 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (-1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P03AtanH3 = N3.frac (9015459058235659117789611401095566758201943403279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc5a278e346f6023
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P03AtanH4 = N3.frac (3313844540440906797598655) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f729951a28a947e7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1189051499924825871481 : Int) * (3313844540440906797598655 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3940331821328955513669785905204917988448458055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH4) = N3.frac (-3940331821328955513669785905204917988448458055) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3940331821328955513669785905204917988448458055 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9015459058235659117789611401095566758201943403279 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH4)) = N3.frac (9015459058235659117789611401095566758201943403279) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9015459058235659117789611401095566758201943403279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9015459058235659117789611401095566758201943403279 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH4)) = q11EdgeS001G023082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P03AtanDown ^ 2) 3 2 q11EdgeS001G023082P03AtanH4 q11EdgeS001G023082P03AtanH3 q11EdgeS001G023082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54504fa7d3513e27 : q11EdgeS001G023082P03AtanH2 = N3.frac (2725434521103558996574452732906716082820266915612543231003112206761673931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanH2_exact : hsum (-q11EdgeS001G023082P03AtanDown ^ 2) 2 4 = q11EdgeS001G023082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge8 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (-1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P03AtanH2 = N3.frac (2725434521103558996574452732906716082820266915612543231003112206761673931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54504fa7d3513e27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P03AtanH3 = N3.frac (9015459058235659117789611401095566758201943403279) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc5a278e346f6023
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1189051499924825871481 : Int) * (9015459058235659117789611401095566758201943403279 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1531406445100852649942117710997199270074447473385968968249477172569457 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH3) = N3.frac (-1531406445100852649942117710997199270074447473385968968249477172569457) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1531406445100852649942117710997199270074447473385968968249477172569457 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2725434521103558996574452732906716082820266915612543231003112206761673931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH3)) = N3.frac (2725434521103558996574452732906716082820266915612543231003112206761673931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2725434521103558996574452732906716082820266915612543231003112206761673931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2725434521103558996574452732906716082820266915612543231003112206761673931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH3)) = q11EdgeS001G023082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P03AtanDown ^ 2) 2 3 q11EdgeS001G023082P03AtanH3 q11EdgeS001G023082P03AtanH2 q11EdgeS001G023082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9e0006f81c601494 : q11EdgeS001G023082P03AtanH1 = N3.frac (1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanH1_exact : hsum (-q11EdgeS001G023082P03AtanDown ^ 2) 1 5 = q11EdgeS001G023082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge8 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (-1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P03AtanH1 = N3.frac (1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e0006f81c601494
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P03AtanH2 = N3.frac (2725434521103558996574452732906716082820266915612543231003112206761673931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_54504fa7d3513e27
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1189051499924825871481 : Int) * (2725434521103558996574452732906716082820266915612543231003112206761673931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-3240682005265086315255789722025043527855942351161292954546956021662407067846366723107434061811 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH2) = N3.frac (-3240682005265086315255789722025043527855942351161292954546956021662407067846366723107434061811) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-3240682005265086315255789722025043527855942351161292954546956021662407067846366723107434061811 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH2)) = N3.frac (1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH2)) = q11EdgeS001G023082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P03AtanDown ^ 2) 1 4 q11EdgeS001G023082P03AtanH2 q11EdgeS001G023082P03AtanH1 q11EdgeS001G023082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2632307b018111f7 : q11EdgeS001G023082P03AtanH0 = N3.frac (1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanH0_exact : hsum (-q11EdgeS001G023082P03AtanDown ^ 2) 0 6 = q11EdgeS001G023082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge8 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (-1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P03AtanH0 = N3.frac (1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2632307b018111f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P03AtanH1 = N3.frac (1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9e0006f81c601494
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1189051499924825871481 : Int) * (1373469712240633990228410544332569092837168456824025062675382205270002650564207112783879848534029 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1633126221441044818367145533318987454266923113276903692898415061621168344780933495417357156361410671888348650209126949 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH1) = N3.frac (-1633126221441044818367145533318987454266923113276903692898415061621168344780933495417357156361410671888348650209126949) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1633126221441044818367145533318987454266923113276903692898415061621168344780933495417357156361410671888348650209126949 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH1)) = N3.frac (1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P03AtanDown ^ 2)) * q11EdgeS001G023082P03AtanH1)) = q11EdgeS001G023082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P03AtanDown ^ 2) 0 5 q11EdgeS001G023082P03AtanH1 q11EdgeS001G023082P03AtanH0 q11EdgeS001G023082P03AtanH1_exact hBridge33
theorem q11EdgeS001G023082P03AtanP0_exact : (q11EdgeS001G023082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c958b03eb3ba4481 : q11EdgeS001G023082P03AtanP1 = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanP1_exact : (q11EdgeS001G023082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P03AtanP1 = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c958b03eb3ba4481
  have hBridge2 : q11EdgeS001G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge10 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1189051499924825871481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P03AtanP0 * (q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1189051499924825871481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1189051499924825871481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P03AtanP0 * (q11EdgeS001G023082P03AtanDown ^ 2)) = q11EdgeS001G023082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03AtanDown ^ 2) 0 q11EdgeS001G023082P03AtanP0 q11EdgeS001G023082P03AtanP1 q11EdgeS001G023082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4dcb2e28f55b933d : q11EdgeS001G023082P03AtanP2 = N3.frac (1413843469473478179452231692598591129133361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanP2_exact : (q11EdgeS001G023082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P03AtanP2 = N3.frac (1413843469473478179452231692598591129133361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4dcb2e28f55b933d
  have hBridge2 : q11EdgeS001G023082P03AtanP1 = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c958b03eb3ba4481
  have hBridge3 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge10 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1189051499924825871481 : Int) * (1189051499924825871481 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1413843469473478179452231692598591129133361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P03AtanP1 * (q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (1413843469473478179452231692598591129133361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1413843469473478179452231692598591129133361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1413843469473478179452231692598591129133361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P03AtanP1 * (q11EdgeS001G023082P03AtanDown ^ 2)) = q11EdgeS001G023082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03AtanDown ^ 2) 1 q11EdgeS001G023082P03AtanP1 q11EdgeS001G023082P03AtanP2 q11EdgeS001G023082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_66134549f58319f7 : q11EdgeS001G023082P03AtanP3 = N3.frac (1681132698036358988814997170507809469701945206471695395095577641) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanP3_exact : (q11EdgeS001G023082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P03AtanP3 = N3.frac (1681132698036358988814997170507809469701945206471695395095577641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66134549f58319f7
  have hBridge2 : q11EdgeS001G023082P03AtanP2 = N3.frac (1413843469473478179452231692598591129133361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4dcb2e28f55b933d
  have hBridge3 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge10 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1413843469473478179452231692598591129133361 : Int) * (1189051499924825871481 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1681132698036358988814997170507809469701945206471695395095577641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P03AtanP2 * (q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (1681132698036358988814997170507809469701945206471695395095577641) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1681132698036358988814997170507809469701945206471695395095577641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1681132698036358988814997170507809469701945206471695395095577641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P03AtanP2 * (q11EdgeS001G023082P03AtanDown ^ 2)) = q11EdgeS001G023082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03AtanDown ^ 2) 2 q11EdgeS001G023082P03AtanP2 q11EdgeS001G023082P03AtanP3 q11EdgeS001G023082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_757963e605af193a : q11EdgeS001G023082P03AtanP4 = N3.frac (1998953356172802024689277138528067130852927075104439851505890017230776064126923156321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanP4_exact : (q11EdgeS001G023082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P03AtanP4 = N3.frac (1998953356172802024689277138528067130852927075104439851505890017230776064126923156321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_757963e605af193a
  have hBridge2 : q11EdgeS001G023082P03AtanP3 = N3.frac (1681132698036358988814997170507809469701945206471695395095577641) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66134549f58319f7
  have hBridge3 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge10 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1681132698036358988814997170507809469701945206471695395095577641 : Int) * (1189051499924825871481 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1998953356172802024689277138528067130852927075104439851505890017230776064126923156321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P03AtanP3 * (q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (1998953356172802024689277138528067130852927075104439851505890017230776064126923156321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1998953356172802024689277138528067130852927075104439851505890017230776064126923156321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1998953356172802024689277138528067130852927075104439851505890017230776064126923156321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P03AtanP3 * (q11EdgeS001G023082P03AtanDown ^ 2)) = q11EdgeS001G023082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03AtanDown ^ 2) 3 q11EdgeS001G023082P03AtanP3 q11EdgeS001G023082P03AtanP4 q11EdgeS001G023082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6b139e60ad5507da : q11EdgeS001G023082P03AtanP5 = N3.frac (2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanP5_exact : (q11EdgeS001G023082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P03AtanP5 = N3.frac (2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6b139e60ad5507da
  have hBridge2 : q11EdgeS001G023082P03AtanP4 = N3.frac (1998953356172802024689277138528067130852927075104439851505890017230776064126923156321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_757963e605af193a
  have hBridge3 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge10 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1998953356172802024689277138528067130852927075104439851505890017230776064126923156321 : Int) * (1189051499924825871481 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P03AtanP4 * (q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P03AtanP4 * (q11EdgeS001G023082P03AtanDown ^ 2)) = q11EdgeS001G023082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03AtanDown ^ 2) 4 q11EdgeS001G023082P03AtanP4 q11EdgeS001G023082P03AtanP5 q11EdgeS001G023082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_553df823689fb7a5 : q11EdgeS001G023082P03AtanP6 = N3.frac (2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanP6_exact : (q11EdgeS001G023082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P03AtanP6 = N3.frac (2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_553df823689fb7a5
  have hBridge2 : q11EdgeS001G023082P03AtanP5 = N3.frac (2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6b139e60ad5507da
  have hBridge3 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34482626059 : Int) * (34482626059 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1189051499924825871481 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P03AtanDown ^ 2) = (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanDown) := pow_two q11EdgeS001G023082P03AtanDown
  have hBridge10 : (q11EdgeS001G023082P03AtanDown ^ 2) = N3.frac (1189051499924825871481) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2376858486437034930159401414106170883388451733060149332061619857078671073373428685081433224618688018781401 : Int) * (1189051499924825871481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P03AtanP5 * (q11EdgeS001G023082P03AtanDown ^ 2)) = N3.frac (2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P03AtanP5 * (q11EdgeS001G023082P03AtanDown ^ 2)) = q11EdgeS001G023082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P03AtanDown ^ 2) 5 q11EdgeS001G023082P03AtanP5 q11EdgeS001G023082P03AtanP6 q11EdgeS001G023082P03AtanP5_exact hBridge19
def q11EdgeS001G023082P03AtanSeries : QI := ⟨((168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Rat) / (6435 * 2 ^ 507)), ((168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G023082P03AtanShifted : QI := ⟨((168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Rat) / (6435 * 2 ^ 507)), ((168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G023082P03AtanPositive : QI := ⟨((77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103 : Rat) / (122737884521484375 * 2 ^ 507)), ((77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G023082P03AtanValue : QI := ⟨((414558450787 : Rat) / 274877906944), ((829116901575 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5ca31fc507506cab : q11EdgeS001G023082P03AtanSeries.lo = N3.frac (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ba32025e42e58fe : q11EdgeS001G023082P03AtanSeries.hi = N3.frac (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanSeries_exact : atser q11EdgeS001G023082P03AtanRatio = q11EdgeS001G023082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P03AtanRatio q11EdgeS001G023082P03AtanDown q11EdgeS001G023082P03AtanUp q11EdgeS001G023082P03AtanH0 q11EdgeS001G023082P03AtanP6 q11EdgeS001G023082P03AtanSeries
    q11EdgeS001G023082P03AtanDown_exact q11EdgeS001G023082P03AtanUp_exact q11EdgeS001G023082P03AtanH0_exact q11EdgeS001G023082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P03AtanDown = N3.frac (34482626059) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G023082P03AtanUp = N3.frac (68965252119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P03AtanH0 = N3.frac (1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2632307b018111f7
  have hBridge7 : q11EdgeS001G023082P03AtanP6 = N3.frac (2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_553df823689fb7a5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (34482626059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34482626059 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (34482626059 : Int) * (1246622430080336056626632844839230697890659216975068446747703519984883297376250698674186597798392716828865626082710803931 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (42986815093222101569710829368878560128597201847953030375131015196636764076180148669819463527871408725638849681369033656991940237929 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanH0) = N3.frac (42986815093222101569710829368878560128597201847953030375131015196636764076180148669819463527871408725638849681369033656991940237929) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34482626059 : Int) * (2826207148407007773927538008303968617089235986373950920730375236443447239437931006975603991030695077555851183258461475459124881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (97455044263791566603449302902855386628759481552138968937964280441033100258434012254181072958379448350210420039754208205914408610905873979 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanP6) = N3.frac (97455044263791566603449302902855386628759481552138968937964280441033100258434012254181072958379448350210420039754208205914408610905873979) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (97455044263791566603449302902855386628759481552138968937964280441033100258434012254181072958379448350210420039754208205914408610905873979 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (97455044263791566603449302902855386628759481552138968937964280441033100258434012254181072958379448350210420039754208205914408610905873979 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanP6) / (13 : Rat)) = N3.frac (97455044263791566603449302902855386628759481552138968937964280441033100258434012254181072958379448350210420039754208205914408610905873979) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((42986815093222101569710829368878560128597201847953030375131015196636764076180148669819463527871408725638849681369033656991940237929 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (97455044263791566603449302902855386628759481552138968937964280441033100258434012254181072958379448350210420039754208205914408610905873979 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanH0) - ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanP6) / (13 : Rat))) = N3.frac (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((42986815093222101569710829368878560128597201847953030375131015196636764076180148669819463527871408725638849681369033656991940237929 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (97455044263791566603449302902855386628759481552138968937964280441033100258434012254181072958379448350210420039754208205914408610905873979 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (168895579674887182052685216907854673689979446415412614665897004943142385843719048759991042810710942069723633556364750406136891710767764652178729071251305493 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanH0) + ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanP6) / (13 : Rat))) = N3.frac (168895579674887182052685216907854673689979446415412614665897004943142385843719048759991042810710942069723633556364750406136891710767764652178729071251305493) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68965252119 : Int) * 549755813888 - (34482626059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G023082P03AtanUp - q11EdgeS001G023082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((168895579674887182052685216907854673689979446415412614665897004943142385843719048759991042810710942069723633556364750406136891710767764652178729071251305493 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanH0) + ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P03AtanUp - q11EdgeS001G023082P03AtanDown)) = N3.frac (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P03AtanSeries.lo = N3.frac (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ca31fc507506cab
  have hBridge52 : q11EdgeS001G023082P03AtanSeries.hi = N3.frac (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ba32025e42e58fe
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanH0) - ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanP6) / (13 : Rat))) = q11EdgeS001G023082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanH0) + ((q11EdgeS001G023082P03AtanDown * q11EdgeS001G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P03AtanUp - q11EdgeS001G023082P03AtanDown)) = q11EdgeS001G023082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_95ad1d68631ea1bc : q11EdgeS001G023082P03AtanShifted.lo = N3.frac (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44acba473ce7a9c2 : q11EdgeS001G023082P03AtanShifted.hi = N3.frac (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanShifted_exact : atanS q11EdgeS001G023082P03AtanReduced = q11EdgeS001G023082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P03AtanReduced q11EdgeS001G023082P03AtanRatio q11EdgeS001G023082P03AtanIndex q11EdgeS001G023082P03AtanSeries q11EdgeS001G023082P03AtanShifted
    q11EdgeS001G023082P03AtanIndex_exact q11EdgeS001G023082P03AtanRatio_exact q11EdgeS001G023082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P03AtanSeries.lo = N3.frac (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ca31fc507506cab
  have hBridge5 : q11EdgeS001G023082P03AtanSeries.hi = N3.frac (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ba32025e42e58fe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P03AtanSeries.lo) = N3.frac (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P03AtanSeries.hi) = N3.frac (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P03AtanShifted.lo = N3.frac (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95ad1d68631ea1bc
  have hBridge17 : q11EdgeS001G023082P03AtanShifted.hi = N3.frac (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44acba473ce7a9c2
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P03AtanSeries.lo) = q11EdgeS001G023082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P03AtanSeries.hi) = q11EdgeS001G023082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ffb4f4527a633a86 : q11EdgeS001G023082P03AtanPositive.lo = N3.frac (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f55f3953253f108 : q11EdgeS001G023082P03AtanPositive.hi = N3.frac (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P03AtanPositive_exact : atanP q11EdgeS001G023082P03AtanMagnitude = q11EdgeS001G023082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P03AtanMagnitude q11EdgeS001G023082P03AtanReduced q11EdgeS001G023082P03AtanShifted q11EdgeS001G023082P03AtanPositive
    q11EdgeS001G023082P03AtanReduced_exact q11EdgeS001G023082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P03AtanMagnitude = N3.frac (139027989094366846311) (8720326440625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8720326440625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8720326440624999999 rfl
  have hInt7 : (1 : Int) * 8720326440625000000 < (139027989094366846311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130307662653741846310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P03AtanShifted.lo = N3.frac (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95ad1d68631ea1bc
  have hBridge24 : q11EdgeS001G023082P03AtanShifted.hi = N3.frac (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44acba473ce7a9c2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (168895579677339385656357508168711677861576007106024459032113934796142712386100551096332008602394800684617868277362490433207967347771207977800826253373617173 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P03AtanShifted.hi) = N3.frac (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (168895579674887085572191395754203736275169572588579852194010268325563137259081412137221786961038810430461404760710883697821052354101640796914204274436066283 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P03AtanShifted.lo) = N3.frac (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P03AtanPositive.lo = N3.frac (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ffb4f4527a633a86
  have hBridge46 : q11EdgeS001G023082P03AtanPositive.hi = N3.frac (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f55f3953253f108
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P03AtanShifted.hi) = q11EdgeS001G023082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P03AtanShifted.lo) = q11EdgeS001G023082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P03AtanValue_exact : atanI q11EdgeS001G023082P03AtanArgument = q11EdgeS001G023082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P03AtanArgument q11EdgeS001G023082P03AtanMagnitude q11EdgeS001G023082P03AtanPositive q11EdgeS001G023082P03AtanValue
    q11EdgeS001G023082P03AtanMagnitude_exact q11EdgeS001G023082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P03AtanArgument = N3.frac (139027989094366846311) (8720326440625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8720326440625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8720326440624999999 rfl
  have hInt7 : (0 : Int) * 8720326440625000000 ≤ (139027989094366846311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139027989094366846311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P03AtanPositive.lo = N3.frac (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ffb4f4527a633a86
  have hBridge10 : q11EdgeS001G023082P03AtanPositive.hi = N3.frac (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f55f3953253f108
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1658233803148 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38705381437800294203458803487240026181648142366408430033388289019718952273685227045117728000526379652389425868010579047319512496825001907738199420824295106028751896444928 rfl
  have hInt13 : (77559030681850052890153332537206181879966305193466989737569437938602858872151277426759696831945943028887670406166388723680326255673159534662756359533614589943642472559103 : Int) * 1099511627776 < ((1658233803148 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12721055480685235419429076637480678272731963996597238717405119070365571602936063874496146618900361683709099064511025095610939275325321589083502422529304893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P03AtanPositive.lo) = N3.frac (1658233803148) 1099511627776 := root129_rdn_cert (1658233803148 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1658233803150 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38707405063125901238491541002488193847916055460854988144785742277920424563920541946682896966562492326021749010975341720777009907382920928425255076900543887170034410192895 rfl
  have hInt17 : (77559030681896826802538266853728158584828303846208601050179924638145921714635315324431917807220391460684463830102977209707035368099545615925935801525346716041337407557121 : Int) * 1099511627776 ≤ (1658233803150 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12719031855359628384396339122232510606464050902150680606007665812164099312700748972930977652864249010076775921546262422153441864767402568396446766453056112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G023082P03AtanPositive.hi) = N3.frac (1658233803150) 1099511627776 := root129_rup_cert (1658233803150 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P03AtanValue.lo = N3.frac (414558450787) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G023082P03AtanValue.hi = N3.frac (829116901575) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658233803148 : Int) * 274877906944 = (414558450787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P03AtanPositive.lo) = q11EdgeS001G023082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658233803150 : Int) * 549755813888 = (829116901575 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P03AtanPositive.hi) = q11EdgeS001G023082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P03 : EV := ⟨⟨((-643084499387 : Rat) / 1099511627776), ((-643084499381 : Rat) / 1099511627776)⟩, ⟨((316634840239 : Rat) / 549755813888), ((1266539360961 : Rat) / 2199023255552)⟩, ⟨((414558450787 : Rat) / 274877906944), ((829116901575 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G023082P03AtU_exact : edge q11EdgeS001G023082P03U q11EdgeS001G023082Y = q11EdgeS001G023082P03 := by
  refine q11Edge082_exact q11EdgeS001G023082P03U q11EdgeS001G023082Y q11EdgeS001G023082P03LogArgument q11EdgeS001G023082P03AtanArgument q11EdgeS001G023082P03LogValue q11EdgeS001G023082P03AtanValue q11EdgeS001G023082P03
    q11EdgeS001G023082P03LogArgument_exact q11EdgeS001G023082P03AtanArgument_exact q11EdgeS001G023082P03LogValue_exact q11EdgeS001G023082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P03U = N3.frac (139027989094366846311) (78310611333376101250) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (78310611333376101250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78310611333376101249 rfl
  have hInt18 : (0 : Int) * 78310611333376101250 ≤ (139027989094366846311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139027989094366846311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P03LogValue.lo = N3.frac (316634840239) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G023082P03LogValue.hi = N3.frac (1266539360961) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316634840239 : Int) * (549755813888 : Int) = (316634840239 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.lo) = N3.frac (316634840239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1266539360961 : Int) * (2199023255552 : Int) = (1266539360961 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.hi) = N3.frac (1266539360961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P03AtanValue.lo = N3.frac (414558450787) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G023082P03AtanValue.hi = N3.frac (829116901575) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316634840239 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233120973649 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.lo) - (1 : Rat)) = N3.frac (-233120973649) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78310611333376101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43051713869647015441502044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139027989094366846311 : Int) * (-233120973649 : Int) * (43051713869647015441502044160000 : Int) = (-32410340182141352953205863858839 : Int) * 78310611333376101250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32410340182141352953205863858839) (43051713869647015441502044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538146423370587693018775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (414558450787 : Int) * (538146423370587693018775552 : Int) = (90377125489560348500546875 : Int) * 62648489066700881 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P03AtanValue.lo) = N3.frac (90377125489560348500546875) (538146423370587693018775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43051713869647015441502044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538146423370587693018775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43051713869647015441502044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32410340182141352953205863858839 : Int) * 538146423370587693018775552 + (90377125489560348500546875 : Int) * 43051713869647015441502044160000) * (43051713869647015441502044160000 : Int) = (-25180170142976525073162113858839 : Int) * 43051713869647015441502044160000 * 538146423370587693018775552 := rfl
  have hBridge57 : ((q11EdgeS001G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P03AtanValue.lo)) = N3.frac (-25180170142976525073162113858839) (43051713869647015441502044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1266539360961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-932483894591 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.hi) - (1 : Rat)) = N3.frac (-932483894591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78310611333376101250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172206855478588061766008176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139027989094366846311 : Int) * (-932483894591 : Int) * (172206855478588061766008176640000 : Int) = (-129641360727870271867351621203801 : Int) * 78310611333376101250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.hi) - (1 : Rat))) = N3.frac (-129641360727870271867351621203801) (172206855478588061766008176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (829116901575 : Int) * (1076292846741175386037551104 : Int) = (180754250979338705162109375 : Int) * 62648489066700881 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P03AtanValue.hi) = N3.frac (180754250979338705162109375) (1076292846741175386037551104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172206855478588061766008176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172206855478588061766008176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-129641360727870271867351621203801 : Int) * 1076292846741175386037551104 + (180754250979338705162109375 : Int) * 172206855478588061766008176640000) * (172206855478588061766008176640000 : Int) = (-100720680571176079041414121203801 : Int) * 172206855478588061766008176640000 * 1076292846741175386037551104 := rfl
  have hBridge77 : ((q11EdgeS001G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P03AtanValue.hi)) = N3.frac (-100720680571176079041414121203801) (172206855478588061766008176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43051713869647015441502044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-643084499387 : Int) * 43051713869647015441502044160000 ≤ (-25180170142976525073162113858839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33561762648447551505649354407936 rfl
  have hInt80 : (-25180170142976525073162113858839 : Int) * 1099511627776 < ((-643084499387 : Int)+1) * 43051713869647015441502044160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9489951221199463935852689752063 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P03AtanValue.lo))) = N3.frac (-643084499387) 1099511627776 := root129_rdn_cert (-643084499387 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172206855478588061766008176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-643084499381 : Int)-1) * 172206855478588061766008176640000 < (-100720680571176079041414121203801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75879627456584977349232688103423 rfl
  have hInt84 : (-100720680571176079041414121203801 : Int) * 1099511627776 ≤ (-643084499381 : Int) * 172206855478588061766008176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96327228022003084416775488536576 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P03AtanValue.hi))) = N3.frac (-643084499381) 1099511627776 := root129_rup_cert (-643084499381 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P03.g.lo = N3.frac (-643084499387) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-643084499387 : Int) * 1099511627776 = (-643084499387 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P03AtanValue.lo))) = q11EdgeS001G023082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P03.g.hi = N3.frac (-643084499381) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-643084499381 : Int) * 1099511627776 = (-643084499381 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P03AtanValue.hi))) = q11EdgeS001G023082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P03.l.lo = N3.frac (316634840239) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316634840239 : Int) * 549755813888 = (316634840239 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.lo) = q11EdgeS001G023082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P03.l.hi = N3.frac (1266539360961) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1266539360961 : Int) * 2199023255552 = (1266539360961 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P03LogValue.hi) = q11EdgeS001G023082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P03.a.lo = N3.frac (414558450787) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (414558450787 : Int) * 274877906944 = (414558450787 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G023082P03AtanValue.lo = q11EdgeS001G023082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P03.a.hi = N3.frac (829116901575) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (829116901575 : Int) * 549755813888 = (829116901575 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G023082P03AtanValue.hi = q11EdgeS001G023082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P03_exact : edge (q11EdgeS001G023082X - pinnedEdge 3) q11EdgeS001G023082Y = q11EdgeS001G023082P03 := by
  rw [q11EdgeS001G023082P03U_exact]
  exact q11EdgeS001G023082P03AtU_exact

end Li2Lean.P0.Q11Data
end
