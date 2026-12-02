/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G031.Coordinates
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
def q11EdgeS001G031082P03U : Rat := ((88953198867711943071 : Rat) / 50150672255273551250)
def q11EdgeS001G031082P03LogArgument : Rat := ((7952178607492710816349048264050344911041 : Rat) / 2515089927655864343192465967786376562500)
def q11EdgeS001G031082P03AtanArgument : Rat := ((29651066289237314357 : Rat) / 2095153632500000000)
theorem q11EdgeS001G031082P03U_exact : q11EdgeS001G031082X - pinnedEdge 3 = q11EdgeS001G031082P03U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50150672255273551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 32 - (20 : Int) * 200602689021094205000) * (50150672255273551250 : Int) = (88953198867711943071 : Int) * 200602689021094205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G031082X - pinnedEdge 3) = N3.frac (88953198867711943071) (50150672255273551250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082P03U = N3.frac (88953198867711943071) (50150672255273551250) := rfl
  have hInt9 : (50150672255273551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50150672255273551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88953198867711943071 : Int) * 50150672255273551250 = (88953198867711943071 : Int) * 50150672255273551250 := rfl
  have hBridge12 : (q11EdgeS001G031082X - pinnedEdge 3) = q11EdgeS001G031082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082P03LogArgument_exact : q11EdgeS001G031082P03U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082P03LogArgument := by
  have hBridge1 : q11EdgeS001G031082P03U = N3.frac (88953198867711943071) (50150672255273551250) := rfl
  have hInt2 : (50150672255273551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50150672255273551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2515089927655864343192465967786376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88953198867711943071 : Int) * (88953198867711943071 : Int) * (2515089927655864343192465967786376562500 : Int) = (7912671588798709310842798264050344911041 : Int) * 50150672255273551250 * 50150672255273551250 := rfl
  have hBridge6 : (q11EdgeS001G031082P03U * q11EdgeS001G031082P03U) = N3.frac (7912671588798709310842798264050344911041) (2515089927655864343192465967786376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03U ^ 2) = (q11EdgeS001G031082P03U * q11EdgeS001G031082P03U) := pow_two q11EdgeS001G031082P03U
  have hBridge8 : (q11EdgeS001G031082P03U ^ 2) = N3.frac (7912671588798709310842798264050344911041) (2515089927655864343192465967786376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt10 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5028368718000000 : Int) * (5028368718000000 : Int) * (1609657553699753179643178219383281 : Int) = (25284491964160963524000000000000 : Int) * 40120537804218841 * 40120537804218841 := rfl
  have hBridge14 : (q11EdgeS001G031082Y * q11EdgeS001G031082Y) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G031082Y ^ 2) = (q11EdgeS001G031082Y * q11EdgeS001G031082Y) := pow_two q11EdgeS001G031082Y
  have hBridge16 : (q11EdgeS001G031082Y ^ 2) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := hBridge15.trans hBridge14
  have hInt17 : (2515089927655864343192465967786376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2515089927655864343192465967786376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7912671588798709310842798264050344911041 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 2515089927655864343192465967786376562500) * (2515089927655864343192465967786376562500 : Int) = (7952178607492710816349048264050344911041 : Int) * 2515089927655864343192465967786376562500 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082P03U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (7952178607492710816349048264050344911041) (2515089927655864343192465967786376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082P03LogArgument = N3.frac (7952178607492710816349048264050344911041) (2515089927655864343192465967786376562500) := rfl
  have hInt23 : (2515089927655864343192465967786376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2515089927655864343192465967786376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7952178607492710816349048264050344911041 : Int) * 2515089927655864343192465967786376562500 = (7952178607492710816349048264050344911041 : Int) * 2515089927655864343192465967786376562500 := rfl
  have hBridge26 : ((q11EdgeS001G031082P03U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082P03AtanArgument_exact : q11EdgeS001G031082P03U / q11EdgeS001G031082Y = q11EdgeS001G031082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G031082P03U = N3.frac (88953198867711943071) (50150672255273551250) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (50150672255273551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095153632500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88953198867711943071 : Int) * 40120537804218841 * (2095153632500000000 : Int) = (29651066289237314357 : Int) * 50150672255273551250 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082P03U / q11EdgeS001G031082Y) = N3.frac (29651066289237314357) (2095153632500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082P03AtanArgument = N3.frac (29651066289237314357) (2095153632500000000) := rfl
  have hInt10 : (2095153632500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095153632500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29651066289237314357 : Int) * 2095153632500000000 = (29651066289237314357 : Int) * 2095153632500000000 := rfl
  have hBridge13 : (q11EdgeS001G031082P03U / q11EdgeS001G031082Y) = q11EdgeS001G031082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082P03LogK : Int := 2
def q11EdgeS001G031082P03LogDown : Rat := ((869105389527 : Rat) / 1099511627776)
def q11EdgeS001G031082P03LogUp : Rat := ((108638173691 : Rat) / 137438953472)
def q11EdgeS001G031082P03LogY : Rat := ((-230406238249 : Rat) / 1968617017303)
theorem q11EdgeS001G031082P03LogK_exact : logRed q11EdgeS001G031082P03LogArgument = q11EdgeS001G031082P03LogK := by
  have hBridge1 : q11EdgeS001G031082P03LogArgument = N3.frac (7952178607492710816349048264050344911041) (2515089927655864343192465967786376562500) := rfl
  have hInt2 : (2515089927655864343192465967786376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (763925307738277301045204010453917016561 : Int) * 7952178607492710816349048264050344911041 + (-2415369097987111497581095732331842912748 : Int) * 2515089927655864343192465967786376562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082P03LogArgument.num = (7952178607492710816349048264050344911041 : Int) ∧ q11EdgeS001G031082P03LogArgument.den = (2515089927655864343192465967786376562500 : Nat) := N3.canonical hInt2 (763925307738277301045204010453917016561) (-2415369097987111497581095732331842912748) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7952178607492710816349048264050344911041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7952178607492710816349048264050344911041 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7952178607492710816349048264050344911041 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2515089927655864343192465967786376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2515089927655864343192465967786376562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2515089927655864343192465967786376562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2515089927655864343192465967786376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7952178607492710816349048264050344911041 : Int) * 1 * (10060359710623457372769863871145506250000 : Int) = (7952178607492710816349048264050344911041 : Int) * 2515089927655864343192465967786376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G031082P03LogArgument / pow2z (2 : Int)) = N3.frac (7952178607492710816349048264050344911041) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10060359710623457372769863871145506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10060359710623457372769863871145506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7952178607492710816349048264050344911041 : Int) * 3 ≤ (4 : Int) * 10060359710623457372769863871145506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16384903020015697042032310692430990266877 rfl
  have hBridge42 : (q11EdgeS001G031082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10060359710623457372769863871145506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10060359710623457372769863871145506249999 rfl
  have hInt45 : (2 : Int) * 10060359710623457372769863871145506250000 ≤ (7952178607492710816349048264050344911041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3735816401231217703507417049860022233123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G031082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7952178607492710816349048264050344911041 : Int) - (Nat.log2 2515089927655864343192465967786376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G031082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G031082P03LogDown_exact : rdn (q11EdgeS001G031082P03LogArgument / pow2z q11EdgeS001G031082P03LogK) = q11EdgeS001G031082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogArgument = N3.frac (7952178607492710816349048264050344911041) (2515089927655864343192465967786376562500) := rfl
  have hInt10 : (2515089927655864343192465967786376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7952178607492710816349048264050344911041 : Int) * 1 * (10060359710623457372769863871145506250000 : Int) = (7952178607492710816349048264050344911041 : Int) * 2515089927655864343192465967786376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P03LogArgument / pow2z q11EdgeS001G031082P03LogK) = N3.frac (7952178607492710816349048264050344911041) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10060359710623457372769863871145506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869105389527 : Int) * 10060359710623457372769863871145506250000 ≤ (7952178607492710816349048264050344911041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6658539754151267535702450851064780924816 rfl
  have hInt18 : (7952178607492710816349048264050344911041 : Int) * 1099511627776 < ((869105389527 : Int)+1) * 10060359710623457372769863871145506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3401819956472189837067413020080725325183 rfl
  have hBridge19 : (rdn (q11EdgeS001G031082P03LogArgument / pow2z q11EdgeS001G031082P03LogK)) = N3.frac (869105389527) 1099511627776 := root129_rdn_cert (869105389527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P03LogDown = N3.frac (869105389527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869105389527 : Int) * 1099511627776 = (869105389527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G031082P03LogArgument / pow2z q11EdgeS001G031082P03LogK)) = q11EdgeS001G031082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P03LogUp_exact : rup (q11EdgeS001G031082P03LogArgument / pow2z q11EdgeS001G031082P03LogK) = q11EdgeS001G031082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G031082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G031082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogArgument = N3.frac (7952178607492710816349048264050344911041) (2515089927655864343192465967786376562500) := rfl
  have hInt10 : (2515089927655864343192465967786376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7952178607492710816349048264050344911041 : Int) * 1 * (10060359710623457372769863871145506250000 : Int) = (7952178607492710816349048264050344911041 : Int) * 2515089927655864343192465967786376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P03LogArgument / pow2z q11EdgeS001G031082P03LogK) = N3.frac (7952178607492710816349048264050344911041) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10060359710623457372769863871145506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869105389528 : Int)-1) * 10060359710623457372769863871145506250000 < (7952178607492710816349048264050344911041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6658539754151267535702450851064780924815 rfl
  have hInt18 : (7952178607492710816349048264050344911041 : Int) * 1099511627776 ≤ (869105389528 : Int) * 10060359710623457372769863871145506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3401819956472189837067413020080725325184 rfl
  have hBridge19 : (rup (q11EdgeS001G031082P03LogArgument / pow2z q11EdgeS001G031082P03LogK)) = N3.frac (869105389528) 1099511627776 := root129_rup_cert (869105389528 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G031082P03LogUp = N3.frac (108638173691) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869105389528 : Int) * 137438953472 = (108638173691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G031082P03LogArgument / pow2z q11EdgeS001G031082P03LogK)) = q11EdgeS001G031082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G031082P03LogY_exact : logCoordinate q11EdgeS001G031082P03LogDown = q11EdgeS001G031082P03LogY := by
  have hBridge1 : q11EdgeS001G031082P03LogDown = N3.frac (869105389527) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((869105389527 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-230406238249 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082P03LogDown - (1 : Rat)) = N3.frac (-230406238249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((869105389527 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1968617017303 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082P03LogDown + (1 : Rat)) = N3.frac (1968617017303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-230406238249 : Int) * 1099511627776 * (1968617017303 : Int) = (-230406238249 : Int) * 1099511627776 * (1968617017303 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082P03LogDown - (1 : Rat)) / (q11EdgeS001G031082P03LogDown + (1 : Rat))) = N3.frac (-230406238249) (1968617017303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082P03LogDown = ((q11EdgeS001G031082P03LogDown - (1 : Rat)) / (q11EdgeS001G031082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082P03LogDown = N3.frac (-230406238249) (1968617017303) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt23 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-230406238249 : Int) * 1968617017303 = (-230406238249 : Int) * 1968617017303 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082P03LogDown = q11EdgeS001G031082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082P03LogH0 : Rat := ((276641800932365506121023979897443496979104497800402745458661176936535916782888817058201777257709282751685391601772909315001092 : Rat) / 275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435)
def q11EdgeS001G031082P03LogH1 : Rat := ((23881909838801107686214858522751701710416345377798504932765486963680127996374397614904962150412563657 : Rat) / 71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715)
def q11EdgeS001G031082P03LogH2 : Rat := ((3703241098697640823155577973191836100831425165558080703130131083133516318752 : Rat) / 18334875424775578859064699660680901360023401591966802043081788139742500850635)
def q11EdgeS001G031082P03LogH3 : Rat := ((136628515792411921092734800955943894308801734379725 : Rat) / 946205546043834811363345073236222416659017122294303)
def q11EdgeS001G031082P03LogH4 : Rat := ((3918887807325550615509628 : Rat) / 34879076647334641812544281)
def q11EdgeS001G031082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P03LogP1 : Rat := ((53087034624054950586001 : Rat) / 3875452960814960201393809)
def q11EdgeS001G031082P03LogP2 : Rat := ((2818233245175609148699291372964149853297172001 : Rat) / 15019135651489441450211826559305117724746303528481)
def q11EdgeS001G031082P03LogP3 : Rat := ((149611645865300307405600345309685483580589314461173820407451039758001 : Rat) / 58205953729446282092268887811685401142931433625291435057402502030928574129)
def q11EdgeS001G031082P03LogP4 : Rat := ((7942438624213045107011821483565412448356903600268514954191271500211509035248042904178344001 : Rat) / 225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361)
def q11EdgeS001G031082P03LogP5 : Rat := ((421640514243029292005087835331443042959319873941737381072642425607995645517477602899284648374042680518268712930001 : Rat) / 874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049)
def q11EdgeS001G031082P03LogP6 : Rat := ((22383644578524030568659721744926615058290272958707896951995954626244997832064257311691088576231177551538958304982743267516111600643516001 : Rat) / 3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641)
theorem q11EdgeS001G031082P03LogH6_exact : hsum (q11EdgeS001G031082P03LogY ^ 2) 6 0 = q11EdgeS001G031082P03LogH6 := by
  have hBridge1 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt2 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge6 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge8 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082P03LogH5_exact : hsum (q11EdgeS001G031082P03LogY ^ 2) 5 1 = q11EdgeS001G031082P03LogH5 := by
  have hBridge1 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt2 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge6 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge8 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53087034624054950586001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3875452960814960201393809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH6)) = q11EdgeS001G031082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 5 0 q11EdgeS001G031082P03LogH6 q11EdgeS001G031082P03LogH5 q11EdgeS001G031082P03LogH6_exact hBridge32
theorem q11EdgeS001G031082P03LogH4_exact : hsum (q11EdgeS001G031082P03LogY ^ 2) 4 2 = q11EdgeS001G031082P03LogH4 := by
  have hBridge1 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt2 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge6 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge8 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogH4 = N3.frac (3918887807325550615509628) (34879076647334641812544281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53087034624054950586001 : Int) * (1 : Int) * (3875452960814960201393809 : Int) = (4826094056732268235091 : Int) * 3875452960814960201393809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH5) = N3.frac (4826094056732268235091) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34879076647334641812544281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3875452960814960201393809 + (4826094056732268235091 : Int) * 9) * (34879076647334641812544281 : Int) = (3918887807325550615509628 : Int) * 9 * 3875452960814960201393809 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH5)) = N3.frac (3918887807325550615509628) (34879076647334641812544281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34879076647334641812544281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34879076647334641812544281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3918887807325550615509628 : Int) * 34879076647334641812544281 = (3918887807325550615509628 : Int) * 34879076647334641812544281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH5)) = q11EdgeS001G031082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 4 1 q11EdgeS001G031082P03LogH5 q11EdgeS001G031082P03LogH4 q11EdgeS001G031082P03LogH5_exact hBridge32
theorem q11EdgeS001G031082P03LogH3_exact : hsum (q11EdgeS001G031082P03LogY ^ 2) 3 3 = q11EdgeS001G031082P03LogH3 := by
  have hBridge1 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt2 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge6 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge8 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogH3 = N3.frac (136628515792411921092734800955943894308801734379725) (946205546043834811363345073236222416659017122294303) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P03LogH4 = N3.frac (3918887807325550615509628) (34879076647334641812544281) := rfl
  have hInt19 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34879076647334641812544281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135172220863404973051906439033746059522716731756329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53087034624054950586001 : Int) * (3918887807325550615509628 : Int) * (135172220863404973051906439033746059522716731756329 : Int) = (208042132715278291546908846028262112297857517628 : Int) * 3875452960814960201393809 * 34879076647334641812544281 := rfl
  have hBridge23 : ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH4) = N3.frac (208042132715278291546908846028262112297857517628) (135172220863404973051906439033746059522716731756329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135172220863404973051906439033746059522716731756329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (946205546043834811363345073236222416659017122294303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135172220863404973051906439033746059522716731756329 + (208042132715278291546908846028262112297857517628 : Int) * 7) * (946205546043834811363345073236222416659017122294303 : Int) = (136628515792411921092734800955943894308801734379725 : Int) * 7 * 135172220863404973051906439033746059522716731756329 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH4)) = N3.frac (136628515792411921092734800955943894308801734379725) (946205546043834811363345073236222416659017122294303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (946205546043834811363345073236222416659017122294303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (946205546043834811363345073236222416659017122294303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136628515792411921092734800955943894308801734379725 : Int) * 946205546043834811363345073236222416659017122294303 = (136628515792411921092734800955943894308801734379725 : Int) * 946205546043834811363345073236222416659017122294303 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH4)) = q11EdgeS001G031082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 3 2 q11EdgeS001G031082P03LogH4 q11EdgeS001G031082P03LogH3 q11EdgeS001G031082P03LogH4_exact hBridge32
theorem q11EdgeS001G031082P03LogH2_exact : hsum (q11EdgeS001G031082P03LogY ^ 2) 2 4 = q11EdgeS001G031082P03LogH2 := by
  have hBridge1 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt2 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge6 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge8 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogH2 = N3.frac (3703241098697640823155577973191836100831425165558080703130131083133516318752) (18334875424775578859064699660680901360023401591966802043081788139742500850635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P03LogH3 = N3.frac (136628515792411921092734800955943894308801734379725) (946205546043834811363345073236222416659017122294303) := rfl
  have hInt19 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (946205546043834811363345073236222416659017122294303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3666975084955115771812939932136180272004680318393360408616357627948500170127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53087034624054950586001 : Int) * (136628515792411921092734800955943894308801734379725 : Int) * (3666975084955115771812939932136180272004680318393360408616357627948500170127 : Int) = (7253202748505010268527608211131165765348969432944058902754691037003229725 : Int) * 3875452960814960201393809 * 946205546043834811363345073236222416659017122294303 := rfl
  have hBridge23 : ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH3) = N3.frac (7253202748505010268527608211131165765348969432944058902754691037003229725) (3666975084955115771812939932136180272004680318393360408616357627948500170127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3666975084955115771812939932136180272004680318393360408616357627948500170127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18334875424775578859064699660680901360023401591966802043081788139742500850635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3666975084955115771812939932136180272004680318393360408616357627948500170127 + (7253202748505010268527608211131165765348969432944058902754691037003229725 : Int) * 5) * (18334875424775578859064699660680901360023401591966802043081788139742500850635 : Int) = (3703241098697640823155577973191836100831425165558080703130131083133516318752 : Int) * 5 * 3666975084955115771812939932136180272004680318393360408616357627948500170127 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH3)) = N3.frac (3703241098697640823155577973191836100831425165558080703130131083133516318752) (18334875424775578859064699660680901360023401591966802043081788139742500850635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18334875424775578859064699660680901360023401591966802043081788139742500850635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18334875424775578859064699660680901360023401591966802043081788139742500850635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3703241098697640823155577973191836100831425165558080703130131083133516318752 : Int) * 18334875424775578859064699660680901360023401591966802043081788139742500850635 = (3703241098697640823155577973191836100831425165558080703130131083133516318752 : Int) * 18334875424775578859064699660680901360023401591966802043081788139742500850635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH3)) = q11EdgeS001G031082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 2 3 q11EdgeS001G031082P03LogH3 q11EdgeS001G031082P03LogH2 q11EdgeS001G031082P03LogH3_exact hBridge32
theorem q11EdgeS001G031082P03LogH1_exact : hsum (q11EdgeS001G031082P03LogY ^ 2) 1 5 = q11EdgeS001G031082P03LogH1 := by
  have hBridge1 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt2 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge6 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge8 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogH1 = N3.frac (23881909838801107686214858522751701710416345377798504932765486963680127996374397614904962150412563657) (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P03LogH2 = N3.frac (3703241098697640823155577973191836100831425165558080703130131083133516318752) (18334875424775578859064699660680901360023401591966802043081788139742500850635) := rfl
  have hInt19 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18334875424775578859064699660680901360023401591966802043081788139742500850635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53087034624054950586001 : Int) * (3703241098697640823155577973191836100831425165558080703130131083133516318752 : Int) * (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 : Int) = (196594088427784954954452451242715365898589762213376596306218928964805454046434576038287118704990752 : Int) * 3875452960814960201393809 * 18334875424775578859064699660680901360023401591966802043081788139742500850635 := rfl
  have hBridge23 : ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH2) = N3.frac (196594088427784954954452451242715365898589762213376596306218928964805454046434576038287118704990752) (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 + (196594088427784954954452451242715365898589762213376596306218928964805454046434576038287118704990752 : Int) * 3) * (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 : Int) = (23881909838801107686214858522751701710416345377798504932765486963680127996374397614904962150412563657 : Int) * 3 * 71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH2)) = N3.frac (23881909838801107686214858522751701710416345377798504932765486963680127996374397614904962150412563657) (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23881909838801107686214858522751701710416345377798504932765486963680127996374397614904962150412563657 : Int) * 71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 = (23881909838801107686214858522751701710416345377798504932765486963680127996374397614904962150412563657 : Int) * 71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH2)) = q11EdgeS001G031082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 1 4 q11EdgeS001G031082P03LogH2 q11EdgeS001G031082P03LogH1 q11EdgeS001G031082P03LogH2_exact hBridge32
theorem q11EdgeS001G031082P03LogH0_exact : hsum (q11EdgeS001G031082P03LogY ^ 2) 0 6 = q11EdgeS001G031082P03LogH0 := by
  have hBridge1 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt2 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge6 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge8 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082P03LogH0 = N3.frac (276641800932365506121023979897443496979104497800402745458661176936535916782888817058201777257709282751685391601772909315001092) (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082P03LogH1 = N3.frac (23881909838801107686214858522751701710416345377798504932765486963680127996374397614904962150412563657) (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715) := rfl
  have hInt19 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53087034624054950586001 : Int) * (23881909838801107686214858522751701710416345377798504932765486963680127996374397614904962150412563657 : Int) * (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 : Int) = (1267819774500992987328105890215226492161211063726738924445355034094464738018441741886522203300693667145850955444864865565657 : Int) * 3875452960814960201393809 * 71055947251119968193781218214526959033553266846755385009377804104145967626983889116600025095122718715 := rfl
  have hBridge23 : ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH1) = N3.frac (1267819774500992987328105890215226492161211063726738924445355034094464738018441741886522203300693667145850955444864865565657) (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 + (1267819774500992987328105890215226492161211063726738924445355034094464738018441741886522203300693667145850955444864865565657 : Int) * 1) * (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 : Int) = (276641800932365506121023979897443496979104497800402745458661176936535916782888817058201777257709282751685391601772909315001092 : Int) * 1 * 275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH1)) = N3.frac (276641800932365506121023979897443496979104497800402745458661176936535916782888817058201777257709282751685391601772909315001092) (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276641800932365506121023979897443496979104497800402745458661176936535916782888817058201777257709282751685391601772909315001092 : Int) * 275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 = (276641800932365506121023979897443496979104497800402745458661176936535916782888817058201777257709282751685391601772909315001092 : Int) * 275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082P03LogY ^ 2) * q11EdgeS001G031082P03LogH1)) = q11EdgeS001G031082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 0 5 q11EdgeS001G031082P03LogH1 q11EdgeS001G031082P03LogH0 q11EdgeS001G031082P03LogH1_exact hBridge32
theorem q11EdgeS001G031082P03LogP0_exact : (q11EdgeS001G031082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P03LogP0 := by
  have hBridge1 : q11EdgeS001G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082P03LogP1_exact : (q11EdgeS001G031082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P03LogP1 := by
  have hBridge1 : q11EdgeS001G031082P03LogP1 = N3.frac (53087034624054950586001) (3875452960814960201393809) := rfl
  have hBridge2 : q11EdgeS001G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt4 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge8 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge10 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53087034624054950586001 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1 * 3875452960814960201393809 := rfl
  have hBridge15 : (q11EdgeS001G031082P03LogP0 * (q11EdgeS001G031082P03LogY ^ 2)) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53087034624054950586001 : Int) * 3875452960814960201393809 = (53087034624054950586001 : Int) * 3875452960814960201393809 := rfl
  have hBridge19 : (q11EdgeS001G031082P03LogP0 * (q11EdgeS001G031082P03LogY ^ 2)) = q11EdgeS001G031082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 0 q11EdgeS001G031082P03LogP0 q11EdgeS001G031082P03LogP1 q11EdgeS001G031082P03LogP0_exact hBridge19
theorem q11EdgeS001G031082P03LogP2_exact : (q11EdgeS001G031082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P03LogP2 := by
  have hBridge1 : q11EdgeS001G031082P03LogP2 = N3.frac (2818233245175609148699291372964149853297172001) (15019135651489441450211826559305117724746303528481) := rfl
  have hBridge2 : q11EdgeS001G031082P03LogP1 = N3.frac (53087034624054950586001) (3875452960814960201393809) := rfl
  have hBridge3 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt4 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge8 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge10 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge9.trans hBridge8
  have hInt11 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15019135651489441450211826559305117724746303528481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53087034624054950586001 : Int) * (53087034624054950586001 : Int) * (15019135651489441450211826559305117724746303528481 : Int) = (2818233245175609148699291372964149853297172001 : Int) * 3875452960814960201393809 * 3875452960814960201393809 := rfl
  have hBridge15 : (q11EdgeS001G031082P03LogP1 * (q11EdgeS001G031082P03LogY ^ 2)) = N3.frac (2818233245175609148699291372964149853297172001) (15019135651489441450211826559305117724746303528481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15019135651489441450211826559305117724746303528481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15019135651489441450211826559305117724746303528481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2818233245175609148699291372964149853297172001 : Int) * 15019135651489441450211826559305117724746303528481 = (2818233245175609148699291372964149853297172001 : Int) * 15019135651489441450211826559305117724746303528481 := rfl
  have hBridge19 : (q11EdgeS001G031082P03LogP1 * (q11EdgeS001G031082P03LogY ^ 2)) = q11EdgeS001G031082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 1 q11EdgeS001G031082P03LogP1 q11EdgeS001G031082P03LogP2 q11EdgeS001G031082P03LogP1_exact hBridge19
theorem q11EdgeS001G031082P03LogP3_exact : (q11EdgeS001G031082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P03LogP3 := by
  have hBridge1 : q11EdgeS001G031082P03LogP3 = N3.frac (149611645865300307405600345309685483580589314461173820407451039758001) (58205953729446282092268887811685401142931433625291435057402502030928574129) := rfl
  have hBridge2 : q11EdgeS001G031082P03LogP2 = N3.frac (2818233245175609148699291372964149853297172001) (15019135651489441450211826559305117724746303528481) := rfl
  have hBridge3 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt4 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge8 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge10 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge9.trans hBridge8
  have hInt11 : (15019135651489441450211826559305117724746303528481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58205953729446282092268887811685401142931433625291435057402502030928574129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2818233245175609148699291372964149853297172001 : Int) * (53087034624054950586001 : Int) * (58205953729446282092268887811685401142931433625291435057402502030928574129 : Int) = (149611645865300307405600345309685483580589314461173820407451039758001 : Int) * 15019135651489441450211826559305117724746303528481 * 3875452960814960201393809 := rfl
  have hBridge15 : (q11EdgeS001G031082P03LogP2 * (q11EdgeS001G031082P03LogY ^ 2)) = N3.frac (149611645865300307405600345309685483580589314461173820407451039758001) (58205953729446282092268887811685401142931433625291435057402502030928574129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58205953729446282092268887811685401142931433625291435057402502030928574129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58205953729446282092268887811685401142931433625291435057402502030928574129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149611645865300307405600345309685483580589314461173820407451039758001 : Int) * 58205953729446282092268887811685401142931433625291435057402502030928574129 = (149611645865300307405600345309685483580589314461173820407451039758001 : Int) * 58205953729446282092268887811685401142931433625291435057402502030928574129 := rfl
  have hBridge19 : (q11EdgeS001G031082P03LogP2 * (q11EdgeS001G031082P03LogY ^ 2)) = q11EdgeS001G031082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 2 q11EdgeS001G031082P03LogP2 q11EdgeS001G031082P03LogP3 q11EdgeS001G031082P03LogP2_exact hBridge19
theorem q11EdgeS001G031082P03LogP4_exact : (q11EdgeS001G031082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P03LogP4 := by
  have hBridge1 : q11EdgeS001G031082P03LogP4 = N3.frac (7942438624213045107011821483565412448356903600268514954191271500211509035248042904178344001) (225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361) := rfl
  have hBridge2 : q11EdgeS001G031082P03LogP3 = N3.frac (149611645865300307405600345309685483580589314461173820407451039758001) (58205953729446282092268887811685401142931433625291435057402502030928574129) := rfl
  have hBridge3 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt4 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge8 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge10 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge9.trans hBridge8
  have hInt11 : (58205953729446282092268887811685401142931433625291435057402502030928574129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149611645865300307405600345309685483580589314461173820407451039758001 : Int) * (53087034624054950586001 : Int) * (225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361 : Int) = (7942438624213045107011821483565412448356903600268514954191271500211509035248042904178344001 : Int) * 58205953729446282092268887811685401142931433625291435057402502030928574129 * 3875452960814960201393809 := rfl
  have hBridge15 : (q11EdgeS001G031082P03LogP3 * (q11EdgeS001G031082P03LogY ^ 2)) = N3.frac (7942438624213045107011821483565412448356903600268514954191271500211509035248042904178344001) (225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7942438624213045107011821483565412448356903600268514954191271500211509035248042904178344001 : Int) * 225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361 = (7942438624213045107011821483565412448356903600268514954191271500211509035248042904178344001 : Int) * 225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361 := rfl
  have hBridge19 : (q11EdgeS001G031082P03LogP3 * (q11EdgeS001G031082P03LogY ^ 2)) = q11EdgeS001G031082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 3 q11EdgeS001G031082P03LogP3 q11EdgeS001G031082P03LogP4 q11EdgeS001G031082P03LogP3_exact hBridge19
theorem q11EdgeS001G031082P03LogP5_exact : (q11EdgeS001G031082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P03LogP5 := by
  have hBridge1 : q11EdgeS001G031082P03LogP5 = N3.frac (421640514243029292005087835331443042959319873941737381072642425607995645517477602899284648374042680518268712930001) (874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049) := rfl
  have hBridge2 : q11EdgeS001G031082P03LogP4 = N3.frac (7942438624213045107011821483565412448356903600268514954191271500211509035248042904178344001) (225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361) := rfl
  have hBridge3 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt4 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge8 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge10 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge9.trans hBridge8
  have hInt11 : (225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7942438624213045107011821483565412448356903600268514954191271500211509035248042904178344001 : Int) * (53087034624054950586001 : Int) * (874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049 : Int) = (421640514243029292005087835331443042959319873941737381072642425607995645517477602899284648374042680518268712930001 : Int) * 225574435717841168869146724490561774709692910624620269871040647949669738498361552751111190778167361 * 3875452960814960201393809 := rfl
  have hBridge15 : (q11EdgeS001G031082P03LogP4 * (q11EdgeS001G031082P03LogY ^ 2)) = N3.frac (421640514243029292005087835331443042959319873941737381072642425607995645517477602899284648374042680518268712930001) (874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421640514243029292005087835331443042959319873941737381072642425607995645517477602899284648374042680518268712930001 : Int) * 874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049 = (421640514243029292005087835331443042959319873941737381072642425607995645517477602899284648374042680518268712930001 : Int) * 874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049 := rfl
  have hBridge19 : (q11EdgeS001G031082P03LogP4 * (q11EdgeS001G031082P03LogY ^ 2)) = q11EdgeS001G031082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 4 q11EdgeS001G031082P03LogP4 q11EdgeS001G031082P03LogP5 q11EdgeS001G031082P03LogP4_exact hBridge19
theorem q11EdgeS001G031082P03LogP6_exact : (q11EdgeS001G031082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P03LogP6 := by
  have hBridge1 : q11EdgeS001G031082P03LogP6 = N3.frac (22383644578524030568659721744926615058290272958707896951995954626244997832064257311691088576231177551538958304982743267516111600643516001) (3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641) := rfl
  have hBridge2 : q11EdgeS001G031082P03LogP5 = N3.frac (421640514243029292005087835331443042959319873941737381072642425607995645517477602899284648374042680518268712930001) (874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049) := rfl
  have hBridge3 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hInt4 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge8 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge10 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge9.trans hBridge8
  have hInt11 : (874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (421640514243029292005087835331443042959319873941737381072642425607995645517477602899284648374042680518268712930001 : Int) * (53087034624054950586001 : Int) * (3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641 : Int) = (22383644578524030568659721744926615058290272958707896951995954626244997832064257311691088576231177551538958304982743267516111600643516001 : Int) * 874203114786871470265701187324534192022042180116431766775288323499814133475778969258143666839392346300125525861358871268049 * 3875452960814960201393809 := rfl
  have hBridge15 : (q11EdgeS001G031082P03LogP5 * (q11EdgeS001G031082P03LogY ^ 2)) = N3.frac (22383644578524030568659721744926615058290272958707896951995954626244997832064257311691088576231177551538958304982743267516111600643516001) (3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22383644578524030568659721744926615058290272958707896951995954626244997832064257311691088576231177551538958304982743267516111600643516001 : Int) * 3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641 = (22383644578524030568659721744926615058290272958707896951995954626244997832064257311691088576231177551538958304982743267516111600643516001 : Int) * 3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641 := rfl
  have hBridge19 : (q11EdgeS001G031082P03LogP5 * (q11EdgeS001G031082P03LogY ^ 2)) = q11EdgeS001G031082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03LogY ^ 2) 5 q11EdgeS001G031082P03LogP5 q11EdgeS001G031082P03LogP6 q11EdgeS001G031082P03LogP5_exact hBridge19
def q11EdgeS001G031082P03LogPositive : QI := ⟨((1265688923883 : Rat) / 1099511627776), ((1265688923889 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082P03LogPositive_exact : logPos q11EdgeS001G031082P03LogArgument q11EdgeS001G031082P03LogK = q11EdgeS001G031082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082P03LogArgument q11EdgeS001G031082P03LogK q11EdgeS001G031082P03LogDown q11EdgeS001G031082P03LogUp q11EdgeS001G031082P03LogY q11EdgeS001G031082P03LogH0 q11EdgeS001G031082P03LogP6 q11EdgeS001G031082P03LogPositive
    q11EdgeS001G031082P03LogDown_exact q11EdgeS001G031082P03LogUp_exact q11EdgeS001G031082P03LogY_exact q11EdgeS001G031082P03LogH0_exact q11EdgeS001G031082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P03LogDown = N3.frac (869105389527) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082P03LogUp = N3.frac (108638173691) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G031082P03LogY = N3.frac (-230406238249) (1968617017303) := rfl
  have hBridge7 : q11EdgeS001G031082P03LogH0 = N3.frac (276641800932365506121023979897443496979104497800402745458661176936535916782888817058201777257709282751685391601772909315001092) (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435) := rfl
  have hBridge8 : q11EdgeS001G031082P03LogP6 = N3.frac (22383644578524030568659721744926615058290272958707896951995954626244997832064257311691088576231177551538958304982743267516111600643516001) (3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (869105389527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869105389526 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1968617017303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1968617017302 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-230406238249 : Int) * 1 < (0 : Int) * 1968617017303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230406238248 rfl
  have hBridge16 : q11EdgeS001G031082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082P03LogY) = N3.frac (230406238249) (1968617017303) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-230406238249) (1968617017303))
  have hInt18 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-230406238249 : Int) * (276641800932365506121023979897443496979104497800402745458661176936535916782888817058201777257709282751685391601772909315001092 : Int) * (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 : Int) = (-63739996695255037138470118940092552950983262694867091418301989913806238395023918389589813990354994873663730643690952674426012993047167908 : Int) * 1968617017303 * 275373981157864513133695874007228270486943286736676006534215821902441452044870375316315255054408589084539540646328044449435435 := rfl
  have hBridge22 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0) = N3.frac (-63739996695255037138470118940092552950983262694867091418301989913806238395023918389589813990354994873663730643690952674426012993047167908) (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63739996695255037138470118940092552950983262694867091418301989913806238395023918389589813990354994873663730643690952674426012993047167908 : Int) * (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 : Int) = (-127479993390510074276940237880185105901966525389734182836603979827612476790047836779179627980709989747327461287381905348852025986094335816 : Int) * 1 * 542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) = N3.frac (-127479993390510074276940237880185105901966525389734182836603979827612476790047836779179627980709989747327461287381905348852025986094335816) (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6669542654836121627250983243589166540879095628756135160766340050495050098305010452544211256747027215146898537047428061812516110376159246157099859327210920815223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230406238249 : Int) * (22383644578524030568659721744926615058290272958707896951995954626244997832064257311691088576231177551538958304982743267516111600643516001 : Int) * (6669542654836121627250983243589166540879095628756135160766340050495050098305010452544211256747027215146898537047428061812516110376159246157099859327210920815223 : Int) = (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249 : Int) * 1968617017303 * 3387933049554441555066567552892384944954838308417822212351494633124238214622913763786421839266129536789055038123925952663329307550718213653048108641 := rfl
  have hBridge32 : ((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) = N3.frac (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249) (6669542654836121627250983243589166540879095628756135160766340050495050098305010452544211256747027215146898537047428061812516110376159246157099859327210920815223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1968617017303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-230406238249 : Int) * (-230406238249 : Int) * (3875452960814960201393809 : Int) = (53087034624054950586001 : Int) * 1968617017303 * 1968617017303 := rfl
  have hBridge37 : (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) = N3.frac (53087034624054950586001) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082P03LogY ^ 2) = (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogY) := pow_two q11EdgeS001G031082P03LogY
  have hBridge39 : (q11EdgeS001G031082P03LogY ^ 2) = N3.frac (53087034624054950586001) (3875452960814960201393809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3875452960814960201393809 - (53087034624054950586001 : Int) * 1) * (3875452960814960201393809 : Int) = (3822365926190905250807808 : Int) * 1 * 3875452960814960201393809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2)) = N3.frac (3822365926190905250807808) (3875452960814960201393809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6669542654836121627250983243589166540879095628756135160766340050495050098305010452544211256747027215146898537047428061812516110376159246157099859327210920815223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3875452960814960201393809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6578181400958474050465721090145787171765877719561759223674960163266406145943346075083614575198483972348415858852117115345705657973993031671652291443396104421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3822365926190905250807808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249 : Int) * 3875452960814960201393809 * (6578181400958474050465721090145787171765877719561759223674960163266406145943346075083614575198483972348415858852117115345705657973993031671652291443396104421376 : Int) = (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249 : Int) * 6669542654836121627250983243589166540879095628756135160766340050495050098305010452544211256747027215146898537047428061812516110376159246157099859327210920815223 * (3822365926190905250807808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))) = N3.frac (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249) (6578181400958474050465721090145787171765877719561759223674960163266406145943346075083614575198483972348415858852117115345705657973993031671652291443396104421376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6578181400958474050465721090145787171765877719561759223674960163266406145943346075083614575198483972348415858852117115345705657973993031671652291443396104421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249 : Int) * (3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688 : Int) = (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249 : Int) * 1 * 6578181400958474050465721090145787171765877719561759223674960163266406145943346075083614575198483972348415858852117115345705657973993031671652291443396104421376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2)))) = N3.frac (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249) (3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G031082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G031082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G031082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G031082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((108638173691 : Int) * 1099511627776 - (869105389527 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G031082P03LogUp - q11EdgeS001G031082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869105389527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (869105389527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (869105389527 : Int) = (1 : Int) * 1099511627776 * (869105389527 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082P03LogUp - q11EdgeS001G031082P03LogDown) / q11EdgeS001G031082P03LogDown) = N3.frac (1) (869105389527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-127479993390510074276940237880185105901966525389734182836603979827612476790047836779179627980709989747327461287381905348852025986094335816 : Int) * 3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688 - (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249 : Int) * 542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805) * (115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080 : Int) = (-27070843500565368807491772333587604467004066847128385872426393317832024446186203051603259983319743285902918805660740254142209239055616265794810145592316697326011 : Int) * 542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 * 3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) = N3.frac (-27070843500565368807491772333587604467004066847128385872426393317832024446186203051603259983319743285902918805660740254142209239055616265794810145592316697326011) (115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10978524638821916187586795718913199949827466973527029649192028318134508853340964919468236452672335578546264412871556236128792668776023679185287008310263808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27070843500565368807491772333587604467004066847128385872426393317832024446186203051603259983319743285902918805660740254142209239055616265794810145592316697326011 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080) * (10978524638821916187586795718913199949827466973527029649192028318134508853340964919468236452672335578546264412871556236128792668776023679185287008310263808000000000000000000000 : Int) = (12637789983220380818611155702249231604072084614792866038969948677009316985853837575521535679784388840185611774293830866525650969465403396881207935033764933544540593842696562997 : Int) * 115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) + ((q11EdgeS001G031082P03LogK : Rat) * L2.lo)) = N3.frac (12637789983220380818611155702249231604072084614792866038969948677009316985853837575521535679784388840185611774293830866525650969465403396881207935033764933544540593842696562997) (10978524638821916187586795718913199949827466973527029649192028318134508853340964919468236452672335578546264412871556236128792668776023679185287008310263808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-127479993390510074276940237880185105901966525389734182836603979827612476790047836779179627980709989747327461287381905348852025986094335816 : Int) * 3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688 + (5157331345640344975974370800971607676141539653923293844319320837698798718739085761634737207585282893441705703823131149128917951903942689443449722249 : Int) * 542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805) * (115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080 : Int) = (-27070843500204355613296948185269398510936054309798478096651762748729671987547287141291523980005311681371949003119820854874590058616592009161534157331275216768581 : Int) * 542105905429847760226246641152827404108265596541274600360073289727654950378161028376470692557647531624270793818340047683328390851976331805 * 3289090700479237025232860545072893585882938859780879611837480081633203072971673037541807287599241986174207929426058557672852828986996515835826145721698052210688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) = N3.frac (-27070843500204355613296948185269398510936054309798478096651762748729671987547287141291523980005311681371949003119820854874590058616592009161534157331275216768581) (115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869105389527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12790908279641477320350013230839030611766984454703420712701311428573567506000950701551472785108163279566364169990227724283316557171653117139323900028825758597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27070843500204355613296948185269398510936054309798478096651762748729671987547287141291523980005311681371949003119820854874590058616592009161534157331275216768581 : Int) * 869105389527 + (1 : Int) * 115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080) * (12790908279641477320350013230839030611766984454703420712701311428573567506000950701551472785108163279566364169990227724283316557171653117139323900028825758597120 : Int) = (-3007871500007988852180990434713334940858257940390550414299844342169674466307547629175266705455610941937327245131499343930751519000100695911696110220770307289949 : Int) * 115118174516773295883150119077551275505902860092330786414311802857162107554008556313963255065973469516097277529912049518549849014544878054253915100259431827374080 * 869105389527 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) + ((q11EdgeS001G031082P03LogUp - q11EdgeS001G031082P03LogDown) / q11EdgeS001G031082P03LogDown)) = N3.frac (-3007871500007988852180990434713334940858257940390550414299844342169674466307547629175266705455610941937327245131499343930751519000100695911696110220770307289949) (12790908279641477320350013230839030611766984454703420712701311428573567506000950701551472785108163279566364169990227724283316557171653117139323900028825758597120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12790908279641477320350013230839030611766984454703420712701311428573567506000950701551472785108163279566364169990227724283316557171653117139323900028825758597120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1219836070980212909731866190990355549980829663725225516576892035348278761482329435496470716963592842060696045874617359569865852086224853242809667590029312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3007871500007988852180990434713334940858257940390550414299844342169674466307547629175266705455610941937327245131499343930751519000100695911696110220770307289949 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 12790908279641477320350013230839030611766984454703420712701311428573567506000950701551472785108163279566364169990227724283316557171653117139323900028825758597120) * (1219836070980212909731866190990355549980829663725225516576892035348278761482329435496470716963592842060696045874617359569865852086224853242809667590029312000000000000000000000 : Int) = (1404198887029715744767223006212637576800038524120955760654122341981748278933987446791764172649205685148870474794477600995992554905108159642831376059787799807537712600416742707 : Int) * 12790908279641477320350013230839030611766984454703420712701311428573567506000950701551472785108163279566364169990227724283316557171653117139323900028825758597120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) + ((q11EdgeS001G031082P03LogUp - q11EdgeS001G031082P03LogDown) / q11EdgeS001G031082P03LogDown)) + ((q11EdgeS001G031082P03LogK : Rat) * L2.hi)) = N3.frac (1404198887029715744767223006212637576800038524120955760654122341981748278933987446791764172649205685148870474794477600995992554905108159642831376059787799807537712600416742707) (1219836070980212909731866190990355549980829663725225516576892035348278761482329435496470716963592842060696045874617359569865852086224853242809667590029312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10978524638821916187586795718913199949827466973527029649192028318134508853340964919468236452672335578546264412871556236128792668776023679185287008310263808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265688923883 : Int) * 10978524638821916187586795718913199949827466973527029649192028318134508853340964919468236452672335578546264412871556236128792668776023679185287008310263808000000000000000000000 ≤ (12637789983220380818611155702249231604072084614792866038969948677009316985853837575521535679784388840185611774293830866525650969465403396881207935033764933544540593842696562997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8356296067009765641237630657385039613361061880864397803962902002256759675391075040354392371335097671222662563081648359793096161584358639384262271944567270092980870071999004672 rfl
  have hInt115 : (12637789983220380818611155702249231604072084614792866038969948677009316985853837575521535679784388840185611774293830866525650969465403396881207935033764933544540593842696562997 : Int) * 1099511627776 < ((1265688923883 : Int)+1) * 10978524638821916187586795718913199949827466973527029649192028318134508853340964919468236452672335578546264412871556236128792668776023679185287008310263808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2622228571812150546349165061528160336466405092662631845229126315877749177949889879113844081337237907323601849789907876335696507191665039801024736365696537907019129928000995327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) + ((q11EdgeS001G031082P03LogK : Rat) * L2.lo))) = N3.frac (1265688923883) 1099511627776 := root129_rdn_cert (1265688923883 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1219836070980212909731866190990355549980829663725225516576892035348278761482329435496470716963592842060696045874617359569865852086224853242809667590029312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265688923889 : Int)-1) * 1219836070980212909731866190990355549980829663725225516576892035348278761482329435496470716963592842060696045874617359569865852086224853242809667590029312000000000000000000000 < (1404198887029715744767223006212637576800038524120955760654122341981748278933987446791764172649205685148870474794477600995992554905108159642831376059787799807537712600416742707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578629151934519875460705808009874805931114513372925129480388939380060731328283604692389969486001945760918518927744016960411536936701715356090599874404839791878629737346629631 rfl
  have hInt119 : (1404198887029715744767223006212637576800038524120955760654122341981748278933987446791764172649205685148870474794477600995992554905108159642831376059787799807537712600416742707 : Int) * 1099511627776 ≤ (1265688923889 : Int) * 1219836070980212909731866190990355549980829663725225516576892035348278761482329435496470716963592842060696045874617359569865852086224853242809667590029312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 641206919045693034271160382980480744049715150352300387096503095968218030154045830804080747477590896299777526946873342609454315149523137886719067715624472208121370262653370368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) + ((q11EdgeS001G031082P03LogUp - q11EdgeS001G031082P03LogDown) / q11EdgeS001G031082P03LogDown)) + ((q11EdgeS001G031082P03LogK : Rat) * L2.hi))) = N3.frac (1265688923889) 1099511627776 := root129_rup_cert (1265688923889 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082P03LogPositive.lo = N3.frac (1265688923883) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G031082P03LogPositive.hi = N3.frac (1265688923889) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265688923883 : Int) * 1099511627776 = (1265688923883 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) + ((q11EdgeS001G031082P03LogK : Rat) * L2.lo))) = q11EdgeS001G031082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265688923889 : Int) * 1099511627776 = (1265688923889 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082P03LogY * q11EdgeS001G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082P03LogY) * q11EdgeS001G031082P03LogP6) / ((1 : Rat) - (q11EdgeS001G031082P03LogY ^ 2))))) + ((q11EdgeS001G031082P03LogUp - q11EdgeS001G031082P03LogDown) / q11EdgeS001G031082P03LogDown)) + ((q11EdgeS001G031082P03LogK : Rat) * L2.hi))) = q11EdgeS001G031082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082P03LogValue : QI := ⟨((1265688923883 : Rat) / 1099511627776), ((1265688923889 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082P03LogValue_exact : logI q11EdgeS001G031082P03LogArgument = q11EdgeS001G031082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082P03LogArgument q11EdgeS001G031082P03LogK q11EdgeS001G031082P03LogPositive q11EdgeS001G031082P03LogValue q11EdgeS001G031082P03LogK_exact q11EdgeS001G031082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P03LogArgument = N3.frac (7952178607492710816349048264050344911041) (2515089927655864343192465967786376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2515089927655864343192465967786376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2515089927655864343192465967786376562499 rfl
  have hInt7 : (0 : Int) * 2515089927655864343192465967786376562500 < (7952178607492710816349048264050344911041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7952178607492710816349048264050344911040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P03LogPositive.lo = N3.frac (1265688923883) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G031082P03LogPositive.hi = N3.frac (1265688923889) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G031082P03LogValue.lo = N3.frac (1265688923883) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G031082P03LogValue.hi = N3.frac (1265688923889) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1265688923883 : Int) * 1099511627776 = (1265688923883 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G031082P03LogPositive.lo = q11EdgeS001G031082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1265688923889 : Int) * 1099511627776 = (1265688923889 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G031082P03LogPositive.hi = q11EdgeS001G031082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082P03AtanMagnitude : Rat := ((29651066289237314357 : Rat) / 2095153632500000000)
def q11EdgeS001G031082P03AtanReduced : Rat := ((2095153632500000000 : Rat) / 29651066289237314357)
def q11EdgeS001G031082P03AtanRatio : Rat := ((2095153632500000000 : Rat) / 29651066289237314357)
def q11EdgeS001G031082P03AtanDown : Rat := ((19422959013 : Rat) / 274877906944)
def q11EdgeS001G031082P03AtanUp : Rat := ((77691836053 : Rat) / 1099511627776)
def q11EdgeS001G031082P03AtanIndex : Nat := 0
theorem q11EdgeS001G031082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082P03AtanArgument = q11EdgeS001G031082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082P03AtanArgument = N3.frac (29651066289237314357) (2095153632500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095153632500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095153632499999999 rfl
  have hInt5 : (0 : Int) * 2095153632500000000 ≤ (29651066289237314357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29651066289237314357 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082P03AtanMagnitude = N3.frac (29651066289237314357) (2095153632500000000) := rfl
  have hInt8 : (2095153632500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095153632500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29651066289237314357 : Int) * 2095153632500000000 = (29651066289237314357 : Int) * 2095153632500000000 := rfl
  have hBridge11 : q11EdgeS001G031082P03AtanArgument = q11EdgeS001G031082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082P03AtanMagnitude = q11EdgeS001G031082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G031082P03AtanMagnitude = N3.frac (29651066289237314357) (2095153632500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095153632500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095153632499999999 rfl
  have hInt5 : (1 : Int) * 2095153632500000000 < (29651066289237314357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27555912656737314356 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095153632500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095153632500000000 * (29651066289237314357 : Int) = (2095153632500000000 : Int) * 1 * (29651066289237314357 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082P03AtanMagnitude) = N3.frac (2095153632500000000) (29651066289237314357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082P03AtanReduced = N3.frac (2095153632500000000) (29651066289237314357) := rfl
  have hInt14 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095153632500000000 : Int) * 29651066289237314357 = (2095153632500000000 : Int) * 29651066289237314357 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082P03AtanMagnitude) = q11EdgeS001G031082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082P03AtanIndex_exact : atIdx q11EdgeS001G031082P03AtanReduced = q11EdgeS001G031082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G031082P03AtanReduced = N3.frac (2095153632500000000) (29651066289237314357) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29651066289237314357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29651066289237314356 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2095153632500000000 : Int) * 8 < (1 : Int) * 29651066289237314357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12889837229237314356 rfl
  have hBridge13 : q11EdgeS001G031082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G031082P03AtanIndex]
theorem q11EdgeS001G031082P03AtanRatio_exact : (q11EdgeS001G031082P03AtanReduced - (q11EdgeS001G031082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082P03AtanReduced * ((q11EdgeS001G031082P03AtanIndex : Rat) / 4)) = q11EdgeS001G031082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G031082P03AtanReduced = N3.frac (2095153632500000000) (29651066289237314357) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G031082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G031082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G031082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095153632500000000 : Int) * 1 - (0 : Int) * 29651066289237314357) * (29651066289237314357 : Int) = (2095153632500000000 : Int) * 29651066289237314357 * 1 := rfl
  have hBridge16 : (q11EdgeS001G031082P03AtanReduced - ((q11EdgeS001G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2095153632500000000) (29651066289237314357) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095153632500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29651066289237314357 * 1 := rfl
  have hBridge22 : (q11EdgeS001G031082P03AtanReduced * ((q11EdgeS001G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082P03AtanReduced * ((q11EdgeS001G031082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2095153632500000000 : Int) * 1 * (29651066289237314357 : Int) = (2095153632500000000 : Int) * 29651066289237314357 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P03AtanReduced - ((q11EdgeS001G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P03AtanReduced * ((q11EdgeS001G031082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2095153632500000000) (29651066289237314357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082P03AtanRatio = N3.frac (2095153632500000000) (29651066289237314357) := rfl
  have hInt35 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29651066289237314357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2095153632500000000 : Int) * 29651066289237314357 = (2095153632500000000 : Int) * 29651066289237314357 := rfl
  have hBridge38 : ((q11EdgeS001G031082P03AtanReduced - ((q11EdgeS001G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082P03AtanReduced * ((q11EdgeS001G031082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082P03AtanDown_exact : rdn q11EdgeS001G031082P03AtanRatio = q11EdgeS001G031082P03AtanDown := by
  have hBridge1 : q11EdgeS001G031082P03AtanRatio = N3.frac (2095153632500000000) (29651066289237314357) := rfl
  have hInt2 : 0 < (29651066289237314357 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77691836052 : Int) * 29651066289237314357 ≤ (2095153632500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464857175170201436 rfl
  have hInt4 : (2095153632500000000 : Int) * 1099511627776 < ((77691836052 : Int)+1) * 29651066289237314357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29186209114067112920 rfl
  have hBridge5 : (rdn q11EdgeS001G031082P03AtanRatio) = N3.frac (77691836052) 1099511627776 := root129_rdn_cert (77691836052 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77691836052 : Int) * 274877906944 = (19422959013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082P03AtanRatio) = q11EdgeS001G031082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082P03AtanUp_exact : rup q11EdgeS001G031082P03AtanRatio = q11EdgeS001G031082P03AtanUp := by
  have hBridge1 : q11EdgeS001G031082P03AtanRatio = N3.frac (2095153632500000000) (29651066289237314357) := rfl
  have hInt2 : 0 < (29651066289237314357 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77691836053 : Int)-1) * 29651066289237314357 < (2095153632500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464857175170201435 rfl
  have hInt4 : (2095153632500000000 : Int) * 1099511627776 ≤ (77691836053 : Int) * 29651066289237314357 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29186209114067112921 rfl
  have hBridge5 : (rup q11EdgeS001G031082P03AtanRatio) = N3.frac (77691836053) 1099511627776 := root129_rup_cert (77691836053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082P03AtanUp = N3.frac (77691836053) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77691836053 : Int) * 1099511627776 = (77691836053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082P03AtanRatio) = q11EdgeS001G031082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082P03AtanH0 : Rat := ((946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G031082P03AtanH1 : Rat := ((12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G031082P03AtanH2 : Rat := ((33096657574503999202642108537651395061884702179109457540841630519190917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G031082P03AtanH3 : Rat := ((62556024543222441724033429498678408624589332631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G031082P03AtanH4 : Rat := ((827741238953671456202975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G031082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082P03AtanP1 : Rat := ((377251336820677934169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G031082P03AtanP2 : Rat := ((142318571132988590855462871199897497720561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G031082P03AtanP3 : Rat := ((53689871214328690524285705568864887682751796593358387915748809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G031082P03AtanP4 : Rat := ((20254575689335533437392252043174637252400674411005658449433147176203690190842154721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G031082P03AtanP5 : Rat := ((7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G031082P03AtanP6 : Rat := ((2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G031082P03AtanH6_exact : hsum (-q11EdgeS001G031082P03AtanDown ^ 2) 6 0 = q11EdgeS001G031082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge8 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (-377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082P03AtanH5_exact : hsum (-q11EdgeS001G031082P03AtanDown ^ 2) 5 1 = q11EdgeS001G031082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge8 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (-377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-377251336820677934169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH6)) = q11EdgeS001G031082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P03AtanDown ^ 2) 5 0 q11EdgeS001G031082P03AtanH6 q11EdgeS001G031082P03AtanH5 q11EdgeS001G031082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a5286954b9f55b7 : q11EdgeS001G031082P03AtanH4 = N3.frac (827741238953671456202975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanH4_exact : hsum (-q11EdgeS001G031082P03AtanDown ^ 2) 4 2 = q11EdgeS001G031082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge8 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (-377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P03AtanH4 = N3.frac (827741238953671456202975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5a5286954b9f55b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-377251336820677934169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-377251336820677934169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH5) = N3.frac (-377251336820677934169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-377251336820677934169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827741238953671456202975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH5)) = N3.frac (827741238953671456202975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827741238953671456202975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827741238953671456202975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH5)) = q11EdgeS001G031082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P03AtanDown ^ 2) 4 1 q11EdgeS001G031082P03AtanH5 q11EdgeS001G031082P03AtanH4 q11EdgeS001G031082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85c2f792f7966019 : q11EdgeS001G031082P03AtanH3 = N3.frac (62556024543222441724033429498678408624589332631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanH3_exact : hsum (-q11EdgeS001G031082P03AtanDown ^ 2) 3 3 = q11EdgeS001G031082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge8 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (-377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P03AtanH3 = N3.frac (62556024543222441724033429498678408624589332631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_85c2f792f7966019
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P03AtanH4 = N3.frac (827741238953671456202975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5a5286954b9f55b7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-377251336820677934169 : Int) * (827741238953671456202975 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-34696276548541863218736165299911053750216975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH4) = N3.frac (-34696276548541863218736165299911053750216975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-34696276548541863218736165299911053750216975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62556024543222441724033429498678408624589332631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH4)) = N3.frac (62556024543222441724033429498678408624589332631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62556024543222441724033429498678408624589332631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62556024543222441724033429498678408624589332631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH4)) = q11EdgeS001G031082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P03AtanDown ^ 2) 3 2 q11EdgeS001G031082P03AtanH4 q11EdgeS001G031082P03AtanH3 q11EdgeS001G031082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb6b3beb26528f5b : q11EdgeS001G031082P03AtanH2 = N3.frac (33096657574503999202642108537651395061884702179109457540841630519190917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanH2_exact : hsum (-q11EdgeS001G031082P03AtanDown ^ 2) 2 4 = q11EdgeS001G031082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge8 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (-377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P03AtanH2 = N3.frac (33096657574503999202642108537651395061884702179109457540841630519190917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fb6b3beb26528f5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P03AtanH3 = N3.frac (62556024543222441724033429498678408624589332631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_85c2f792f7966019
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-377251336820677934169 : Int) * (62556024543222441724033429498678408624589332631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-23599343885117804877530809911357985607251949892105551175603461568639 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH3) = N3.frac (-23599343885117804877530809911357985607251949892105551175603461568639) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-23599343885117804877530809911357985607251949892105551175603461568639 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33096657574503999202642108537651395061884702179109457540841630519190917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH3)) = N3.frac (33096657574503999202642108537651395061884702179109457540841630519190917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33096657574503999202642108537651395061884702179109457540841630519190917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33096657574503999202642108537651395061884702179109457540841630519190917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH3)) = q11EdgeS001G031082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P03AtanDown ^ 2) 2 3 q11EdgeS001G031082P03AtanH3 q11EdgeS001G031082P03AtanH2 q11EdgeS001G031082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_177a5aebd739a2a3 : q11EdgeS001G031082P03AtanH1 = N3.frac (12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanH1_exact : hsum (-q11EdgeS001G031082P03AtanDown ^ 2) 1 5 = q11EdgeS001G031082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge8 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (-377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P03AtanH1 = N3.frac (12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_177a5aebd739a2a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P03AtanH2 = N3.frac (33096657574503999202642108537651395061884702179109457540841630519190917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fb6b3beb26528f5b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-377251336820677934169 : Int) * (33096657574503999202642108537651395061884702179109457540841630519190917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-12485758314277849802682398446139143930689831029499579443533141920531275357398296672868742973 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH2) = N3.frac (-12485758314277849802682398446139143930689831029499579443533141920531275357398296672868742973) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-12485758314277849802682398446139143930689831029499579443533141920531275357398296672868742973 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH2)) = N3.frac (12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH2)) = q11EdgeS001G031082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P03AtanDown ^ 2) 1 4 q11EdgeS001G031082P03AtanH2 q11EdgeS001G031082P03AtanH1 q11EdgeS001G031082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d3b9f40c583d2d3 : q11EdgeS001G031082P03AtanH0 = N3.frac (946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanH0_exact : hsum (-q11EdgeS001G031082P03AtanDown ^ 2) 0 6 = q11EdgeS001G031082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge8 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (-377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082P03AtanH0 = N3.frac (946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9d3b9f40c583d2d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082P03AtanH1 = N3.frac (12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_177a5aebd739a2a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-377251336820677934169 : Int) * (12510684339277600742005578245263352040284975811893668565588025742261394980469959220071121607241 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1573224130511331577798332598414018241744282902516612123887438598389352455496086831536526958280592348620440957239243 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH1) = N3.frac (-1573224130511331577798332598414018241744282902516612123887438598389352455496086831536526958280592348620440957239243) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1573224130511331577798332598414018241744282902516612123887438598389352455496086831536526958280592348620440957239243 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH1)) = N3.frac (946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082P03AtanDown ^ 2)) * q11EdgeS001G031082P03AtanH1)) = q11EdgeS001G031082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082P03AtanDown ^ 2) 0 5 q11EdgeS001G031082P03AtanH1 q11EdgeS001G031082P03AtanH0 q11EdgeS001G031082P03AtanH1_exact hBridge33
theorem q11EdgeS001G031082P03AtanP0_exact : (q11EdgeS001G031082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8fb1846b60ce9efb : q11EdgeS001G031082P03AtanP1 = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanP1_exact : (q11EdgeS001G031082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G031082P03AtanP1 = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8fb1846b60ce9efb
  have hBridge2 : q11EdgeS001G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge10 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (377251336820677934169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P03AtanP0 * (q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377251336820677934169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (377251336820677934169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P03AtanP0 * (q11EdgeS001G031082P03AtanDown ^ 2)) = q11EdgeS001G031082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03AtanDown ^ 2) 0 q11EdgeS001G031082P03AtanP0 q11EdgeS001G031082P03AtanP1 q11EdgeS001G031082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_47f23df2f96514a5 : q11EdgeS001G031082P03AtanP2 = N3.frac (142318571132988590855462871199897497720561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanP2_exact : (q11EdgeS001G031082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G031082P03AtanP2 = N3.frac (142318571132988590855462871199897497720561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_47f23df2f96514a5
  have hBridge2 : q11EdgeS001G031082P03AtanP1 = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8fb1846b60ce9efb
  have hBridge3 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge10 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377251336820677934169 : Int) * (377251336820677934169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (142318571132988590855462871199897497720561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P03AtanP1 * (q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (142318571132988590855462871199897497720561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142318571132988590855462871199897497720561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (142318571132988590855462871199897497720561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P03AtanP1 * (q11EdgeS001G031082P03AtanDown ^ 2)) = q11EdgeS001G031082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03AtanDown ^ 2) 1 q11EdgeS001G031082P03AtanP1 q11EdgeS001G031082P03AtanP2 q11EdgeS001G031082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7381d136de5b963 : q11EdgeS001G031082P03AtanP3 = N3.frac (53689871214328690524285705568864887682751796593358387915748809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanP3_exact : (q11EdgeS001G031082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G031082P03AtanP3 = N3.frac (53689871214328690524285705568864887682751796593358387915748809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b7381d136de5b963
  have hBridge2 : q11EdgeS001G031082P03AtanP2 = N3.frac (142318571132988590855462871199897497720561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_47f23df2f96514a5
  have hBridge3 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge10 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142318571132988590855462871199897497720561 : Int) * (377251336820677934169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (53689871214328690524285705568864887682751796593358387915748809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P03AtanP2 * (q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (53689871214328690524285705568864887682751796593358387915748809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53689871214328690524285705568864887682751796593358387915748809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (53689871214328690524285705568864887682751796593358387915748809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P03AtanP2 * (q11EdgeS001G031082P03AtanDown ^ 2)) = q11EdgeS001G031082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03AtanDown ^ 2) 2 q11EdgeS001G031082P03AtanP2 q11EdgeS001G031082P03AtanP3 q11EdgeS001G031082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_866d0ce32335c86c : q11EdgeS001G031082P03AtanP4 = N3.frac (20254575689335533437392252043174637252400674411005658449433147176203690190842154721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanP4_exact : (q11EdgeS001G031082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G031082P03AtanP4 = N3.frac (20254575689335533437392252043174637252400674411005658449433147176203690190842154721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_866d0ce32335c86c
  have hBridge2 : q11EdgeS001G031082P03AtanP3 = N3.frac (53689871214328690524285705568864887682751796593358387915748809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b7381d136de5b963
  have hBridge3 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge10 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53689871214328690524285705568864887682751796593358387915748809 : Int) * (377251336820677934169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (20254575689335533437392252043174637252400674411005658449433147176203690190842154721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P03AtanP3 * (q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (20254575689335533437392252043174637252400674411005658449433147176203690190842154721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20254575689335533437392252043174637252400674411005658449433147176203690190842154721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (20254575689335533437392252043174637252400674411005658449433147176203690190842154721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P03AtanP3 * (q11EdgeS001G031082P03AtanDown ^ 2)) = q11EdgeS001G031082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03AtanDown ^ 2) 3 q11EdgeS001G031082P03AtanP3 q11EdgeS001G031082P03AtanP4 q11EdgeS001G031082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f3da124758d7973 : q11EdgeS001G031082P03AtanP5 = N3.frac (7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanP5_exact : (q11EdgeS001G031082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G031082P03AtanP5 = N3.frac (7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f3da124758d7973
  have hBridge2 : q11EdgeS001G031082P03AtanP4 = N3.frac (20254575689335533437392252043174637252400674411005658449433147176203690190842154721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_866d0ce32335c86c
  have hBridge3 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge10 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20254575689335533437392252043174637252400674411005658449433147176203690190842154721 : Int) * (377251336820677934169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P03AtanP4 * (q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P03AtanP4 * (q11EdgeS001G031082P03AtanDown ^ 2)) = q11EdgeS001G031082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03AtanDown ^ 2) 4 q11EdgeS001G031082P03AtanP4 q11EdgeS001G031082P03AtanP5 q11EdgeS001G031082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bdd57295a6b3f58c : q11EdgeS001G031082P03AtanP6 = N3.frac (2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanP6_exact : (q11EdgeS001G031082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G031082P03AtanP6 = N3.frac (2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bdd57295a6b3f58c
  have hBridge2 : q11EdgeS001G031082P03AtanP5 = N3.frac (7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f3da124758d7973
  have hBridge3 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19422959013 : Int) * (19422959013 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (377251336820677934169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082P03AtanDown ^ 2) = (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanDown) := pow_two q11EdgeS001G031082P03AtanDown
  have hBridge10 : (q11EdgeS001G031082P03AtanDown ^ 2) = N3.frac (377251336820677934169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7641065755537434275722434145021058490102654325649033465094847828957864506264278135390786154790950561849 : Int) * (377251336820677934169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082P03AtanP5 * (q11EdgeS001G031082P03AtanDown ^ 2)) = N3.frac (2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082P03AtanP5 * (q11EdgeS001G031082P03AtanDown ^ 2)) = q11EdgeS001G031082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082P03AtanDown ^ 2) 5 q11EdgeS001G031082P03AtanP5 q11EdgeS001G031082P03AtanP6 q11EdgeS001G031082P03AtanP5_exact hBridge19
def q11EdgeS001G031082P03AtanSeries : QI := ⟨((18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Rat) / (5005 * 2 ^ 494)), ((18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G031082P03AtanShifted : QI := ⟨((18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Rat) / (5005 * 2 ^ 494)), ((18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G031082P03AtanPositive : QI := ⟨((7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G031082P03AtanValue : QI := ⟨((1649545906149 : Rat) / 1099511627776), ((1649545906151 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_835d13b905a9997a : q11EdgeS001G031082P03AtanSeries.lo = N3.frac (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8114aefebde3d51a : q11EdgeS001G031082P03AtanSeries.hi = N3.frac (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanSeries_exact : atser q11EdgeS001G031082P03AtanRatio = q11EdgeS001G031082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082P03AtanRatio q11EdgeS001G031082P03AtanDown q11EdgeS001G031082P03AtanUp q11EdgeS001G031082P03AtanH0 q11EdgeS001G031082P03AtanP6 q11EdgeS001G031082P03AtanSeries
    q11EdgeS001G031082P03AtanDown_exact q11EdgeS001G031082P03AtanUp_exact q11EdgeS001G031082P03AtanH0_exact q11EdgeS001G031082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P03AtanDown = N3.frac (19422959013) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G031082P03AtanUp = N3.frac (77691836053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082P03AtanH0 = N3.frac (946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9d3b9f40c583d2d3
  have hBridge7 : q11EdgeS001G031082P03AtanP6 = N3.frac (2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bdd57295a6b3f58c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (19422959013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19422959013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (19422959013 : Int) * (946537549970230824467666069811291688942986943293058198323618371441273327671155543505619254799887690258289045059518517 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (18384560037337232673784675617715515118927180693375224633463264938357661579886972863857381121161822124889987505697938301205543721 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanH0) = N3.frac (18384560037337232673784675617715515118927180693375224633463264938357661579886972863857381121161822124889987505697938301205543721) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19422959013 : Int) * (2882602271011200537632431380127712067709399160156441626532901284456641358609734194798539898697734569198170249418047184918481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (55988665760631266106358278755755574196585140682575188380075594943976399083917501928396598244651270613489273029042717575171688209219253 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanP6) = N3.frac (55988665760631266106358278755755574196585140682575188380075594943976399083917501928396598244651270613489273029042717575171688209219253) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (55988665760631266106358278755755574196585140682575188380075594943976399083917501928396598244651270613489273029042717575171688209219253 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (55988665760631266106358278755755574196585140682575188380075594943976399083917501928396598244651270613489273029042717575171688209219253 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanP6) / (13 : Rat)) = N3.frac (55988665760631266106358278755755574196585140682575188380075594943976399083917501928396598244651270613489273029042717575171688209219253) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((18384560037337232673784675617715515118927180693375224633463264938357661579886972863857381121161822124889987505697938301205543721 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (55988665760631266106358278755755574196585140682575188380075594943976399083917501928396598244651270613489273029042717575171688209219253 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanH0) - ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanP6) / (13 : Rat))) = N3.frac (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((18384560037337232673784675617715515118927180693375224633463264938357661579886972863857381121161822124889987505697938301205543721 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (55988665760631266106358278755755574196585140682575188380075594943976399083917501928396598244651270613489273029042717575171688209219253 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18058275065506242191988476750346104420215317031546125735940440996469292077493447756423453984168957236976410421951097935050227135346877824679095077998133 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanH0) + ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanP6) / (13 : Rat))) = N3.frac (18058275065506242191988476750346104420215317031546125735940440996469292077493447756423453984168957236976410421951097935050227135346877824679095077998133) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77691836053 : Int) * 274877906944 - (19422959013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G031082P03AtanUp - q11EdgeS001G031082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((18058275065506242191988476750346104420215317031546125735940440996469292077493447756423453984168957236976410421951097935050227135346877824679095077998133 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanH0) + ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P03AtanUp - q11EdgeS001G031082P03AtanDown)) = N3.frac (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082P03AtanSeries.lo = N3.frac (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_835d13b905a9997a
  have hBridge52 : q11EdgeS001G031082P03AtanSeries.hi = N3.frac (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8114aefebde3d51a
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanH0) - ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanP6) / (13 : Rat))) = q11EdgeS001G031082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanH0) + ((q11EdgeS001G031082P03AtanDown * q11EdgeS001G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G031082P03AtanUp - q11EdgeS001G031082P03AtanDown)) = q11EdgeS001G031082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_85c11de1992dc5b4 : q11EdgeS001G031082P03AtanShifted.lo = N3.frac (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a315f650172dd4ab : q11EdgeS001G031082P03AtanShifted.hi = N3.frac (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanShifted_exact : atanS q11EdgeS001G031082P03AtanReduced = q11EdgeS001G031082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082P03AtanReduced q11EdgeS001G031082P03AtanRatio q11EdgeS001G031082P03AtanIndex q11EdgeS001G031082P03AtanSeries q11EdgeS001G031082P03AtanShifted
    q11EdgeS001G031082P03AtanIndex_exact q11EdgeS001G031082P03AtanRatio_exact q11EdgeS001G031082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P03AtanSeries.lo = N3.frac (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_835d13b905a9997a
  have hBridge5 : q11EdgeS001G031082P03AtanSeries.hi = N3.frac (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8114aefebde3d51a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G031082P03AtanSeries.lo) = N3.frac (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G031082P03AtanSeries.hi) = N3.frac (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G031082P03AtanShifted.lo = N3.frac (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85c11de1992dc5b4
  have hBridge17 : q11EdgeS001G031082P03AtanShifted.hi = N3.frac (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a315f650172dd4ab
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G031082P03AtanSeries.lo) = q11EdgeS001G031082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G031082P03AtanSeries.hi) = q11EdgeS001G031082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G031082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c00dc82c5bf343c5 : q11EdgeS001G031082P03AtanPositive.lo = N3.frac (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf2d88573724b1d2 : q11EdgeS001G031082P03AtanPositive.hi = N3.frac (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082P03AtanPositive_exact : atanP q11EdgeS001G031082P03AtanMagnitude = q11EdgeS001G031082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082P03AtanMagnitude q11EdgeS001G031082P03AtanReduced q11EdgeS001G031082P03AtanShifted q11EdgeS001G031082P03AtanPositive
    q11EdgeS001G031082P03AtanReduced_exact q11EdgeS001G031082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P03AtanMagnitude = N3.frac (29651066289237314357) (2095153632500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095153632500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095153632499999999 rfl
  have hInt7 : (1 : Int) * 2095153632500000000 < (29651066289237314357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27555912656737314356 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082P03AtanShifted.lo = N3.frac (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85c11de1992dc5b4
  have hBridge24 : q11EdgeS001G031082P03AtanShifted.hi = N3.frac (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a315f650172dd4ab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (18058275065739063172154845549526863822358002643990284136595802717538659018094990133191937606968802754341043167271521385971146317462547628272772924608053 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P03AtanShifted.hi) = N3.frac (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (18058275065506199080715841064271202524340675099753994365382115413574239419285340894596159367692472371595762040472725548309994772454344942479173979173323 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P03AtanShifted.lo) = N3.frac (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082P03AtanPositive.lo = N3.frac (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c00dc82c5bf343c5
  have hBridge46 : q11EdgeS001G031082P03AtanPositive.hi = N3.frac (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf2d88573724b1d2
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082P03AtanShifted.hi) = q11EdgeS001G031082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082P03AtanShifted.lo) = q11EdgeS001G031082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082P03AtanValue_exact : atanI q11EdgeS001G031082P03AtanArgument = q11EdgeS001G031082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082P03AtanArgument q11EdgeS001G031082P03AtanMagnitude q11EdgeS001G031082P03AtanPositive q11EdgeS001G031082P03AtanValue
    q11EdgeS001G031082P03AtanMagnitude_exact q11EdgeS001G031082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P03AtanArgument = N3.frac (29651066289237314357) (2095153632500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095153632500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095153632499999999 rfl
  have hInt7 : (0 : Int) * 2095153632500000000 ≤ (29651066289237314357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29651066289237314357 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082P03AtanPositive.lo = N3.frac (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c00dc82c5bf343c5
  have hBridge10 : q11EdgeS001G031082P03AtanPositive.hi = N3.frac (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf2d88573724b1d2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1649545906149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3542970958171769498777845146893316770840810088696873575287591333455005493563262598168699995614724064159421900082207550378613370874625135979791553325709442032894738432 rfl
  have hInt13 : (7325151342376711266324536510379000207040578743364442120532149768585095933656702512150589075862859458670560763797168421274520022198190077152050883081618643914158119007 : Int) * 1099511627776 < ((1649545906149 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1339638883806837100617434270330057404244106693815057865353058848709052491684527067050716268708018846982744909374867495743798228586261697757077925074290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G031082P03AtanPositive.lo) = N3.frac (1649545906149) 1099511627776 := root129_rdn_cert (1649545906149 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1649545906151 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3543875093930505717756451147613485582666232916201900076308817598322052718842579781704872927199651554230878638288169133515969634397129731795787997558469607343075098623 rfl
  have hInt17 : (7325151342381152796413322661495777648950544328534899845503294401477689839189252405338092758109279879445870513095138562787573987215633126901126055730311818622393247649 : Int) * 1099511627776 ≤ (1649545906151 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1338734748048100881638828269609888592418683866310031364331832583842005266405209883514543337123091356911288171168905912606441965063757101941081480841530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G031082P03AtanPositive.hi) = N3.frac (1649545906151) 1099511627776 := root129_rup_cert (1649545906151 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082P03AtanValue.lo = N3.frac (1649545906149) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082P03AtanValue.hi = N3.frac (1649545906151) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649545906149 : Int) * 1099511627776 = (1649545906149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082P03AtanPositive.lo) = q11EdgeS001G031082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649545906151 : Int) * 1099511627776 = (1649545906151 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082P03AtanPositive.hi) = q11EdgeS001G031082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082P03 : EV := ⟨⟨((-620996280115 : Rat) / 1099511627776), ((-620996280109 : Rat) / 1099511627776)⟩, ⟨((1265688923883 : Rat) / 2199023255552), ((1265688923889 : Rat) / 2199023255552)⟩, ⟨((1649545906149 : Rat) / 1099511627776), ((1649545906151 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082P03AtU_exact : edge q11EdgeS001G031082P03U q11EdgeS001G031082Y = q11EdgeS001G031082P03 := by
  refine q11Edge082_exact q11EdgeS001G031082P03U q11EdgeS001G031082Y q11EdgeS001G031082P03LogArgument q11EdgeS001G031082P03AtanArgument q11EdgeS001G031082P03LogValue q11EdgeS001G031082P03AtanValue q11EdgeS001G031082P03
    q11EdgeS001G031082P03LogArgument_exact q11EdgeS001G031082P03AtanArgument_exact q11EdgeS001G031082P03LogValue_exact q11EdgeS001G031082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082P03U = N3.frac (88953198867711943071) (50150672255273551250) := rfl
  have hBridge5 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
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
  have hInt17 : 0 < (50150672255273551250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50150672255273551249 rfl
  have hInt18 : (0 : Int) * 50150672255273551250 ≤ (88953198867711943071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88953198867711943071 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082P03LogValue.lo = N3.frac (1265688923883) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G031082P03LogValue.hi = N3.frac (1265688923889) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1265688923883 : Int) * (2199023255552 : Int) = (1265688923883 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.lo) = N3.frac (1265688923883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1265688923889 : Int) * (2199023255552 : Int) = (1265688923889 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.hi) = N3.frac (1265688923889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082P03AtanValue.lo = N3.frac (1649545906149) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082P03AtanValue.hi = N3.frac (1649545906151) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1265688923883 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933334331669 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.lo) - (1 : Rat)) = N3.frac (-933334331669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50150672255273551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88953198867711943071 : Int) * (-933334331669 : Int) * (110282494570913006670095319040000 : Int) = (-83023074415015573929381160415499 : Int) * 50150672255273551250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.lo) - (1 : Rat))) = N3.frac (-83023074415015573929381160415499) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1649545906149 : Int) * (344632795534103145844047872 : Int) = (64800976823317151929546875 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082P03AtanValue.lo) = N3.frac (64800976823317151929546875) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-83023074415015573929381160415499 : Int) * 344632795534103145844047872 + (64800976823317151929546875 : Int) * 110282494570913006670095319040000) * (110282494570913006670095319040000 : Int) = (-62286761831554085311926160415499 : Int) * 110282494570913006670095319040000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P03AtanValue.lo)) = N3.frac (-62286761831554085311926160415499) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1265688923889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933334331663 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.hi) - (1 : Rat)) = N3.frac (-933334331663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50150672255273551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (88953198867711943071 : Int) * (-933334331663 : Int) * (110282494570913006670095319040000 : Int) = (-83023074414481854736174888757073 : Int) * 50150672255273551250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.hi) - (1 : Rat))) = N3.frac (-83023074414481854736174888757073) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1649545906151 : Int) * (344632795534103145844047872 : Int) = (64800976823395720190765625 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082P03AtanValue.hi) = N3.frac (64800976823395720190765625) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110282494570913006670095319040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-83023074414481854736174888757073 : Int) * 344632795534103145844047872 + (64800976823395720190765625 : Int) * 110282494570913006670095319040000) * (110282494570913006670095319040000 : Int) = (-62286761830995224275129888757073 : Int) * 110282494570913006670095319040000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P03AtanValue.hi)) = N3.frac (-62286761830995224275129888757073) (110282494570913006670095319040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110282494570913006670095319040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-620996280115 : Int) * 110282494570913006670095319040000 ≤ (-62286761831554085311926160415499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31600760300670791951130900299776 rfl
  have hInt80 : (-62286761831554085311926160415499 : Int) * 1099511627776 < ((-620996280115 : Int)+1) * 110282494570913006670095319040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78681734270242214718964418740223 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P03AtanValue.lo))) = N3.frac (-620996280115) 1099511627776 := root129_rdn_cert (-620996280115 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110282494570913006670095319040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-620996280109 : Int)-1) * 110282494570913006670095319040000 < (-62286761830995224275129888757073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94662495714557441844520631140351 rfl
  have hInt84 : (-62286761830995224275129888757073 : Int) * 1099511627776 ≤ (-620996280109 : Int) * 110282494570913006670095319040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15619998856355564825574687899648 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P03AtanValue.hi))) = N3.frac (-620996280109) 1099511627776 := root129_rup_cert (-620996280109 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082P03.g.lo = N3.frac (-620996280115) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-620996280115 : Int) * 1099511627776 = (-620996280115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P03AtanValue.lo))) = q11EdgeS001G031082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082P03.g.hi = N3.frac (-620996280109) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-620996280109 : Int) * 1099511627776 = (-620996280109 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082P03AtanValue.hi))) = q11EdgeS001G031082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082P03.l.lo = N3.frac (1265688923883) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1265688923883 : Int) * 2199023255552 = (1265688923883 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.lo) = q11EdgeS001G031082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082P03.l.hi = N3.frac (1265688923889) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1265688923889 : Int) * 2199023255552 = (1265688923889 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082P03LogValue.hi) = q11EdgeS001G031082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082P03.a.lo = N3.frac (1649545906149) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1649545906149 : Int) * 1099511627776 = (1649545906149 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082P03AtanValue.lo = q11EdgeS001G031082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082P03.a.hi = N3.frac (1649545906151) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1649545906151 : Int) * 1099511627776 = (1649545906151 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082P03AtanValue.hi = q11EdgeS001G031082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082P03_exact : edge (q11EdgeS001G031082X - pinnedEdge 3) q11EdgeS001G031082Y = q11EdgeS001G031082P03 := by
  rw [q11EdgeS001G031082P03U_exact]
  exact q11EdgeS001G031082P03AtU_exact

end Li2Lean.P0.Q11Data
end
