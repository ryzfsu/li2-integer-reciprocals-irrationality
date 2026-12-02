/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082F04U : Rat := ((38394521595326398407949 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082F04LogArgument : Rat := ((1497422484885600372940852036238021641826386601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082F04AtanArgument : Rat := ((38394521595326398407949 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082F04U_exact : q11EdgeS004G024082X + frequencyEdge 4 = q11EdgeS004G024082F04U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 2 + (9 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (38394521595326398407949 : Int) * 5887976825446319005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G024082X + frequencyEdge 4) = N3.frac (38394521595326398407949) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082F04U = N3.frac (38394521595326398407949) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38394521595326398407949 : Int) * 5887976825446319005000 = (38394521595326398407949 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X + frequencyEdge 4) = q11EdgeS004G024082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082F04LogArgument_exact : q11EdgeS004G024082F04U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082F04LogArgument := by
  have hBridge1 : q11EdgeS004G024082F04U = N3.frac (38394521595326398407949) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38394521595326398407949 : Int) * (38394521595326398407949 : Int) * (34668271096992912541193318904224190025000000 : Int) = (1474139288533985165470249536238021641826386601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082F04U * q11EdgeS004G024082F04U) = N3.frac (1474139288533985165470249536238021641826386601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04U ^ 2) = (q11EdgeS004G024082F04U * q11EdgeS004G024082F04U) := pow_two q11EdgeS004G024082F04U
  have hBridge8 : (q11EdgeS004G024082F04U ^ 2) = N3.frac (1474139288533985165470249536238021641826386601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1474139288533985165470249536238021641826386601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (1497422484885600372940852036238021641826386601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082F04U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (1497422484885600372940852036238021641826386601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082F04LogArgument = N3.frac (1497422484885600372940852036238021641826386601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1497422484885600372940852036238021641826386601 : Int) * 34668271096992912541193318904224190025000000 = (1497422484885600372940852036238021641826386601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082F04U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082F04AtanArgument_exact : q11EdgeS004G024082F04U / q11EdgeS004G024082Y = q11EdgeS004G024082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G024082F04U = N3.frac (38394521595326398407949) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38394521595326398407949 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (38394521595326398407949 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082F04U / q11EdgeS004G024082Y) = N3.frac (38394521595326398407949) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082F04AtanArgument = N3.frac (38394521595326398407949) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (38394521595326398407949 : Int) * 4825266453950000000000 = (38394521595326398407949 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082F04U / q11EdgeS004G024082Y) = q11EdgeS004G024082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082F04LogK : Int := 6
def q11EdgeS004G024082F04LogDown : Rat := ((742048033821 : Rat) / 1099511627776)
def q11EdgeS004G024082F04LogUp : Rat := ((371024016911 : Rat) / 549755813888)
def q11EdgeS004G024082F04LogY : Rat := ((-357463593955 : Rat) / 1841559661597)
theorem q11EdgeS004G024082F04LogK_exact : logRed q11EdgeS004G024082F04LogArgument = q11EdgeS004G024082F04LogK := by
  have hBridge1 : q11EdgeS004G024082F04LogArgument = N3.frac (1497422484885600372940852036238021641826386601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5616321880241771131449982540407304012173401 : Int) * 1497422484885600372940852036238021641826386601 + (-242585118891564075389535454543953772718922819 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082F04LogArgument.num = (1497422484885600372940852036238021641826386601 : Int) ∧ q11EdgeS004G024082F04LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (5616321880241771131449982540407304012173401) (-242585118891564075389535454543953772718922819) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1497422484885600372940852036238021641826386601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1497422484885600372940852036238021641826386601 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1497422484885600372940852036238021641826386601 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2218769350207546402636372409870348161600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1497422484885600372940852036238021641826386601 : Int) * 1 * (2218769350207546402636372409870348161600000000 : Int) = (1497422484885600372940852036238021641826386601 : Int) * 34668271096992912541193318904224190025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082F04LogArgument / pow2z (6 : Int)) = N3.frac (1497422484885600372940852036238021641826386601) (2218769350207546402636372409870348161600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2218769350207546402636372409870348161600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218769350207546402636372409870348161599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1497422484885600372940852036238021641826386601 : Int) * 3 ≤ (4 : Int) * 2218769350207546402636372409870348161600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4382809946173384491722933530767327720920840197 rfl
  have hBridge42 : (q11EdgeS004G024082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2218769350207546402636372409870348161600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218769350207546402636372409870348161599999999 rfl
  have hInt45 : (2 : Int) * 2218769350207546402636372409870348161600000000 ≤ (1497422484885600372940852036238021641826386601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54728754241708313549811288973368602279159803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G024082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1497422484885600372940852036238021641826386601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS004G024082F04LogDown_exact : rdn (q11EdgeS004G024082F04LogArgument / pow2z q11EdgeS004G024082F04LogK) = q11EdgeS004G024082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogArgument = N3.frac (1497422484885600372940852036238021641826386601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2218769350207546402636372409870348161600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1497422484885600372940852036238021641826386601 : Int) * 1 * (2218769350207546402636372409870348161600000000 : Int) = (1497422484885600372940852036238021641826386601 : Int) * 34668271096992912541193318904224190025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F04LogArgument / pow2z q11EdgeS004G024082F04LogK) = N3.frac (1497422484885600372940852036238021641826386601) (2218769350207546402636372409870348161600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2218769350207546402636372409870348161600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (742048033821 : Int) * 2218769350207546402636372409870348161600000000 ≤ (1497422484885600372940852036238021641826386601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1141636842287128968207927942444403780185829376 rfl
  have hInt18 : (1497422484885600372940852036238021641826386601 : Int) * 1099511627776 < ((742048033821 : Int)+1) * 2218769350207546402636372409870348161600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1077132507920417434428444467425944381414170623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082F04LogArgument / pow2z q11EdgeS004G024082F04LogK)) = N3.frac (742048033821) 1099511627776 := root129_rdn_cert (742048033821 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F04LogDown = N3.frac (742048033821) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (742048033821 : Int) * 1099511627776 = (742048033821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082F04LogArgument / pow2z q11EdgeS004G024082F04LogK)) = q11EdgeS004G024082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F04LogUp_exact : rup (q11EdgeS004G024082F04LogArgument / pow2z q11EdgeS004G024082F04LogK) = q11EdgeS004G024082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogArgument = N3.frac (1497422484885600372940852036238021641826386601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2218769350207546402636372409870348161600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1497422484885600372940852036238021641826386601 : Int) * 1 * (2218769350207546402636372409870348161600000000 : Int) = (1497422484885600372940852036238021641826386601 : Int) * 34668271096992912541193318904224190025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F04LogArgument / pow2z q11EdgeS004G024082F04LogK) = N3.frac (1497422484885600372940852036238021641826386601) (2218769350207546402636372409870348161600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2218769350207546402636372409870348161600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((742048033822 : Int)-1) * 2218769350207546402636372409870348161600000000 < (1497422484885600372940852036238021641826386601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141636842287128968207927942444403780185829375 rfl
  have hInt18 : (1497422484885600372940852036238021641826386601 : Int) * 1099511627776 ≤ (742048033822 : Int) * 2218769350207546402636372409870348161600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1077132507920417434428444467425944381414170624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082F04LogArgument / pow2z q11EdgeS004G024082F04LogK)) = N3.frac (742048033822) 1099511627776 := root129_rup_cert (742048033822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082F04LogUp = N3.frac (371024016911) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (742048033822 : Int) * 549755813888 = (371024016911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082F04LogArgument / pow2z q11EdgeS004G024082F04LogK)) = q11EdgeS004G024082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082F04LogY_exact : logCoordinate q11EdgeS004G024082F04LogDown = q11EdgeS004G024082F04LogY := by
  have hBridge1 : q11EdgeS004G024082F04LogDown = N3.frac (742048033821) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((742048033821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-357463593955 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082F04LogDown - (1 : Rat)) = N3.frac (-357463593955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((742048033821 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1841559661597 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082F04LogDown + (1 : Rat)) = N3.frac (1841559661597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-357463593955 : Int) * 1099511627776 * (1841559661597 : Int) = (-357463593955 : Int) * 1099511627776 * (1841559661597 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082F04LogDown - (1 : Rat)) / (q11EdgeS004G024082F04LogDown + (1 : Rat))) = N3.frac (-357463593955) (1841559661597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082F04LogDown = ((q11EdgeS004G024082F04LogDown - (1 : Rat)) / (q11EdgeS004G024082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082F04LogDown = N3.frac (-357463593955) (1841559661597) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt23 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-357463593955 : Int) * 1841559661597 = (-357463593955 : Int) * 1841559661597 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082F04LogDown = q11EdgeS004G024082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082F04LogH0 : Rat := ((314874028755987281307514027233245087228730436044665749880993243219537983082320944471256819586995395410495435126142074090912732 : Rat) / 310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957)
def q11EdgeS004G024082F04LogH1 : Rat := ((31266064167449980021309066928865232705533114332876561580179681017814327528113730103743060291777722151 : Rat) / 91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973)
def q11EdgeS004G024082F04LogH2 : Rat := ((27779562011683335792317402028888372013153586065837618896930638749174109464672 : Rat) / 135150606609161643673412832344435031049761297356151988383757434113805525173985)
def q11EdgeS004G024082F04LogH3 : Rat := ((1173015172406207574038037031218450769751535309023519 : Rat) / 7970331928682849098656958522673252266766058215585733)
def q11EdgeS004G024082F04LogH4 : Rat := ((38454783848462854735372724 : Rat) / 335742856734904458502450491)
def q11EdgeS004G024082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F04LogP1 : Rat := ((127780221003225112542025 : Rat) / 3391341987221257156590409)
def q11EdgeS004G024082F04LogP2 : Rat := ((16327784879633052186750053925958726957391100625 : Rat) / 11501200474289825539187530335747838768782190787281)
def q11EdgeS004G024082F04LogP3 : Rat := ((2086367960412628751126245874008142718934547002328522631398806316265625 : Rat) / 39004504071908122272269215683819633780594891011876475724028119513363787929)
def q11EdgeS004G024082F04LogP4 : Rat := ((266596559075573724486271584360556000337414869532238128425912595446530803523327055948875390625 : Rat) / 132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961)
def q11EdgeS004G024082F04LogP5 : Rat := ((34065767237376170122984236174275205742642543593906121502483643805896623140099336264145245263320565034498558603515625 : Rat) / 448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049)
def q11EdgeS004G024082F04LogP6 : Rat := ((4352931266236352411619489099481576851422353014136042230551266505220835144821427053725523023936177732768103320529548917612107711445556640625 : Rat) / 1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041)
theorem q11EdgeS004G024082F04LogH6_exact : hsum (q11EdgeS004G024082F04LogY ^ 2) 6 0 = q11EdgeS004G024082F04LogH6 := by
  have hBridge1 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt2 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge6 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge8 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082F04LogH5_exact : hsum (q11EdgeS004G024082F04LogY ^ 2) 5 1 = q11EdgeS004G024082F04LogH5 := by
  have hBridge1 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt2 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge6 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge8 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127780221003225112542025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3391341987221257156590409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH6)) = q11EdgeS004G024082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 5 0 q11EdgeS004G024082F04LogH6 q11EdgeS004G024082F04LogH5 q11EdgeS004G024082F04LogH6_exact hBridge32
theorem q11EdgeS004G024082F04LogH4_exact : hsum (q11EdgeS004G024082F04LogY ^ 2) 4 2 = q11EdgeS004G024082F04LogH4 := by
  have hBridge1 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt2 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge6 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge8 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogH4 = N3.frac (38454783848462854735372724) (335742856734904458502450491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37304761859433828722494499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127780221003225112542025 : Int) * (1 : Int) * (37304761859433828722494499 : Int) = (127780221003225112542025 : Int) * 3391341987221257156590409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH5) = N3.frac (127780221003225112542025) (37304761859433828722494499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37304761859433828722494499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (335742856734904458502450491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37304761859433828722494499 + (127780221003225112542025 : Int) * 9) * (335742856734904458502450491 : Int) = (38454783848462854735372724 : Int) * 9 * 37304761859433828722494499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH5)) = N3.frac (38454783848462854735372724) (335742856734904458502450491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335742856734904458502450491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (335742856734904458502450491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38454783848462854735372724 : Int) * 335742856734904458502450491 = (38454783848462854735372724 : Int) * 335742856734904458502450491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH5)) = q11EdgeS004G024082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 4 1 q11EdgeS004G024082F04LogH5 q11EdgeS004G024082F04LogH4 q11EdgeS004G024082F04LogH5_exact hBridge32
theorem q11EdgeS004G024082F04LogH3_exact : hsum (q11EdgeS004G024082F04LogY ^ 2) 3 3 = q11EdgeS004G024082F04LogH3 := by
  have hBridge1 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt2 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge6 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge8 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogH3 = N3.frac (1173015172406207574038037031218450769751535309023519) (7970331928682849098656958522673252266766058215585733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F04LogH4 = N3.frac (38454783848462854735372724) (335742856734904458502450491) := rfl
  have hInt19 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (335742856734904458502450491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1138618846954692728379565503239036038109436887940819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127780221003225112542025 : Int) * (38454783848462854735372724 : Int) * (1138618846954692728379565503239036038109436887940819 : Int) = (4913760778787835094067361139916390234585488726100 : Int) * 3391341987221257156590409 * 335742856734904458502450491 := rfl
  have hBridge23 : ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH4) = N3.frac (4913760778787835094067361139916390234585488726100) (1138618846954692728379565503239036038109436887940819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1138618846954692728379565503239036038109436887940819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7970331928682849098656958522673252266766058215585733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1138618846954692728379565503239036038109436887940819 + (4913760778787835094067361139916390234585488726100 : Int) * 7) * (7970331928682849098656958522673252266766058215585733 : Int) = (1173015172406207574038037031218450769751535309023519 : Int) * 7 * 1138618846954692728379565503239036038109436887940819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH4)) = N3.frac (1173015172406207574038037031218450769751535309023519) (7970331928682849098656958522673252266766058215585733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7970331928682849098656958522673252266766058215585733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7970331928682849098656958522673252266766058215585733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1173015172406207574038037031218450769751535309023519 : Int) * 7970331928682849098656958522673252266766058215585733 = (1173015172406207574038037031218450769751535309023519 : Int) * 7970331928682849098656958522673252266766058215585733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH4)) = q11EdgeS004G024082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 3 2 q11EdgeS004G024082F04LogH4 q11EdgeS004G024082F04LogH3 q11EdgeS004G024082F04LogH4_exact hBridge32
theorem q11EdgeS004G024082F04LogH2_exact : hsum (q11EdgeS004G024082F04LogY ^ 2) 2 4 = q11EdgeS004G024082F04LogH2 := by
  have hBridge1 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt2 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge6 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge8 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogH2 = N3.frac (27779562011683335792317402028888372013153586065837618896930638749174109464672) (135150606609161643673412832344435031049761297356151988383757434113805525173985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F04LogH3 = N3.frac (1173015172406207574038037031218450769751535309023519) (7970331928682849098656958522673252266766058215585733) := rfl
  have hInt19 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7970331928682849098656958522673252266766058215585733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27030121321832328734682566468887006209952259471230397676751486822761105034797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127780221003225112542025 : Int) * (1173015172406207574038037031218450769751535309023519 : Int) * (27030121321832328734682566468887006209952259471230397676751486822761105034797 : Int) = (149888137970201411526967112000273160640265318921444244035830385282600885975 : Int) * 3391341987221257156590409 * 7970331928682849098656958522673252266766058215585733 := rfl
  have hBridge23 : ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH3) = N3.frac (149888137970201411526967112000273160640265318921444244035830385282600885975) (27030121321832328734682566468887006209952259471230397676751486822761105034797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27030121321832328734682566468887006209952259471230397676751486822761105034797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135150606609161643673412832344435031049761297356151988383757434113805525173985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27030121321832328734682566468887006209952259471230397676751486822761105034797 + (149888137970201411526967112000273160640265318921444244035830385282600885975 : Int) * 5) * (135150606609161643673412832344435031049761297356151988383757434113805525173985 : Int) = (27779562011683335792317402028888372013153586065837618896930638749174109464672 : Int) * 5 * 27030121321832328734682566468887006209952259471230397676751486822761105034797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH3)) = N3.frac (27779562011683335792317402028888372013153586065837618896930638749174109464672) (135150606609161643673412832344435031049761297356151988383757434113805525173985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135150606609161643673412832344435031049761297356151988383757434113805525173985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135150606609161643673412832344435031049761297356151988383757434113805525173985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27779562011683335792317402028888372013153586065837618896930638749174109464672 : Int) * 135150606609161643673412832344435031049761297356151988383757434113805525173985 = (27779562011683335792317402028888372013153586065837618896930638749174109464672 : Int) * 135150606609161643673412832344435031049761297356151988383757434113805525173985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH3)) = q11EdgeS004G024082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 2 3 q11EdgeS004G024082F04LogH3 q11EdgeS004G024082F04LogH2 q11EdgeS004G024082F04LogH3_exact hBridge32
theorem q11EdgeS004G024082F04LogH1_exact : hsum (q11EdgeS004G024082F04LogY ^ 2) 1 5 = q11EdgeS004G024082F04LogH1 := by
  have hBridge1 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt2 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge6 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge8 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogH1 = N3.frac (31266064167449980021309066928865232705533114332876561580179681017814327528113730103743060291777722151) (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F04LogH2 = N3.frac (27779562011683335792317402028888372013153586065837618896930638749174109464672) (135150606609161643673412832344435031049761297356151988383757434113805525173985) := rfl
  have hInt19 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135150606609161643673412832344435031049761297356151988383757434113805525173985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127780221003225112542025 : Int) * (27779562011683335792317402028888372013153586065837618896930638749174109464672 : Int) * (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 : Int) = (709935714645138688683073779848739400818802440876711424291422284626436884736087146211384785170568160 : Int) * 3391341987221257156590409 * 135150606609161643673412832344435031049761297356151988383757434113805525173985 := rfl
  have hBridge23 : ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH2) = N3.frac (709935714645138688683073779848739400818802440876711424291422284626436884736087146211384785170568160) (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 + (709935714645138688683073779848739400818802440876711424291422284626436884736087146211384785170568160 : Int) * 3) * (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 : Int) = (31266064167449980021309066928865232705533114332876561580179681017814327528113730103743060291777722151 : Int) * 3 * 91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH2)) = N3.frac (31266064167449980021309066928865232705533114332876561580179681017814327528113730103743060291777722151) (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31266064167449980021309066928865232705533114332876561580179681017814327528113730103743060291777722151 : Int) * 91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 = (31266064167449980021309066928865232705533114332876561580179681017814327528113730103743060291777722151 : Int) * 91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH2)) = q11EdgeS004G024082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 1 4 q11EdgeS004G024082F04LogH2 q11EdgeS004G024082F04LogH1 q11EdgeS004G024082F04LogH2_exact hBridge32
theorem q11EdgeS004G024082F04LogH0_exact : hsum (q11EdgeS004G024082F04LogY ^ 2) 0 6 = q11EdgeS004G024082F04LogH0 := by
  have hBridge1 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt2 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge6 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge8 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082F04LogH0 = N3.frac (314874028755987281307514027233245087228730436044665749880993243219537983082320944471256819586995395410495435126142074090912732) (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082F04LogH1 = N3.frac (31266064167449980021309066928865232705533114332876561580179681017814327528113730103743060291777722151) (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973) := rfl
  have hInt19 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127780221003225112542025 : Int) * (31266064167449980021309066928865232705533114332876561580179681017814327528113730103743060291777722151 : Int) * (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 : Int) = (3995184589217776029254658651802750262840582682772819675084387349714214450412372950954301978047869367476443458692675760895775 : Int) * 3391341987221257156590409 * 91668385358414523997877979447049479914142935675999550467664776199563671930132928872595026519821461973 := rfl
  have hBridge23 : ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH1) = N3.frac (3995184589217776029254658651802750262840582682772819675084387349714214450412372950954301978047869367476443458692675760895775) (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 + (3995184589217776029254658651802750262840582682772819675084387349714214450412372950954301978047869367476443458692675760895775 : Int) * 1) * (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 : Int) = (314874028755987281307514027233245087228730436044665749880993243219537983082320944471256819586995395410495435126142074090912732 : Int) * 1 * 310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH1)) = N3.frac (314874028755987281307514027233245087228730436044665749880993243219537983082320944471256819586995395410495435126142074090912732) (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (314874028755987281307514027233245087228730436044665749880993243219537983082320944471256819586995395410495435126142074090912732 : Int) * 310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 = (314874028755987281307514027233245087228730436044665749880993243219537983082320944471256819586995395410495435126142074090912732 : Int) * 310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082F04LogY ^ 2) * q11EdgeS004G024082F04LogH1)) = q11EdgeS004G024082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 0 5 q11EdgeS004G024082F04LogH1 q11EdgeS004G024082F04LogH0 q11EdgeS004G024082F04LogH1_exact hBridge32
theorem q11EdgeS004G024082F04LogP0_exact : (q11EdgeS004G024082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F04LogP0 := by
  have hBridge1 : q11EdgeS004G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082F04LogP1_exact : (q11EdgeS004G024082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F04LogP1 := by
  have hBridge1 : q11EdgeS004G024082F04LogP1 = N3.frac (127780221003225112542025) (3391341987221257156590409) := rfl
  have hBridge2 : q11EdgeS004G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt4 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge8 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge10 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (127780221003225112542025 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1 * 3391341987221257156590409 := rfl
  have hBridge15 : (q11EdgeS004G024082F04LogP0 * (q11EdgeS004G024082F04LogY ^ 2)) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127780221003225112542025 : Int) * 3391341987221257156590409 = (127780221003225112542025 : Int) * 3391341987221257156590409 := rfl
  have hBridge19 : (q11EdgeS004G024082F04LogP0 * (q11EdgeS004G024082F04LogY ^ 2)) = q11EdgeS004G024082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 0 q11EdgeS004G024082F04LogP0 q11EdgeS004G024082F04LogP1 q11EdgeS004G024082F04LogP0_exact hBridge19
theorem q11EdgeS004G024082F04LogP2_exact : (q11EdgeS004G024082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F04LogP2 := by
  have hBridge1 : q11EdgeS004G024082F04LogP2 = N3.frac (16327784879633052186750053925958726957391100625) (11501200474289825539187530335747838768782190787281) := rfl
  have hBridge2 : q11EdgeS004G024082F04LogP1 = N3.frac (127780221003225112542025) (3391341987221257156590409) := rfl
  have hBridge3 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt4 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge8 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge10 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge9.trans hBridge8
  have hInt11 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11501200474289825539187530335747838768782190787281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127780221003225112542025 : Int) * (127780221003225112542025 : Int) * (11501200474289825539187530335747838768782190787281 : Int) = (16327784879633052186750053925958726957391100625 : Int) * 3391341987221257156590409 * 3391341987221257156590409 := rfl
  have hBridge15 : (q11EdgeS004G024082F04LogP1 * (q11EdgeS004G024082F04LogY ^ 2)) = N3.frac (16327784879633052186750053925958726957391100625) (11501200474289825539187530335747838768782190787281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11501200474289825539187530335747838768782190787281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11501200474289825539187530335747838768782190787281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16327784879633052186750053925958726957391100625 : Int) * 11501200474289825539187530335747838768782190787281 = (16327784879633052186750053925958726957391100625 : Int) * 11501200474289825539187530335747838768782190787281 := rfl
  have hBridge19 : (q11EdgeS004G024082F04LogP1 * (q11EdgeS004G024082F04LogY ^ 2)) = q11EdgeS004G024082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 1 q11EdgeS004G024082F04LogP1 q11EdgeS004G024082F04LogP2 q11EdgeS004G024082F04LogP1_exact hBridge19
theorem q11EdgeS004G024082F04LogP3_exact : (q11EdgeS004G024082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F04LogP3 := by
  have hBridge1 : q11EdgeS004G024082F04LogP3 = N3.frac (2086367960412628751126245874008142718934547002328522631398806316265625) (39004504071908122272269215683819633780594891011876475724028119513363787929) := rfl
  have hBridge2 : q11EdgeS004G024082F04LogP2 = N3.frac (16327784879633052186750053925958726957391100625) (11501200474289825539187530335747838768782190787281) := rfl
  have hBridge3 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt4 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge8 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge10 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge9.trans hBridge8
  have hInt11 : (11501200474289825539187530335747838768782190787281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39004504071908122272269215683819633780594891011876475724028119513363787929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16327784879633052186750053925958726957391100625 : Int) * (127780221003225112542025 : Int) * (39004504071908122272269215683819633780594891011876475724028119513363787929 : Int) = (2086367960412628751126245874008142718934547002328522631398806316265625 : Int) * 11501200474289825539187530335747838768782190787281 * 3391341987221257156590409 := rfl
  have hBridge15 : (q11EdgeS004G024082F04LogP2 * (q11EdgeS004G024082F04LogY ^ 2)) = N3.frac (2086367960412628751126245874008142718934547002328522631398806316265625) (39004504071908122272269215683819633780594891011876475724028119513363787929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39004504071908122272269215683819633780594891011876475724028119513363787929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39004504071908122272269215683819633780594891011876475724028119513363787929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2086367960412628751126245874008142718934547002328522631398806316265625 : Int) * 39004504071908122272269215683819633780594891011876475724028119513363787929 = (2086367960412628751126245874008142718934547002328522631398806316265625 : Int) * 39004504071908122272269215683819633780594891011876475724028119513363787929 := rfl
  have hBridge19 : (q11EdgeS004G024082F04LogP2 * (q11EdgeS004G024082F04LogY ^ 2)) = q11EdgeS004G024082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 2 q11EdgeS004G024082F04LogP2 q11EdgeS004G024082F04LogP3 q11EdgeS004G024082F04LogP2_exact hBridge19
theorem q11EdgeS004G024082F04LogP4_exact : (q11EdgeS004G024082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F04LogP4 := by
  have hBridge1 : q11EdgeS004G024082F04LogP4 = N3.frac (266596559075573724486271584360556000337414869532238128425912595446530803523327055948875390625) (132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961) := rfl
  have hBridge2 : q11EdgeS004G024082F04LogP3 = N3.frac (2086367960412628751126245874008142718934547002328522631398806316265625) (39004504071908122272269215683819633780594891011876475724028119513363787929) := rfl
  have hBridge3 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt4 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge8 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge10 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge9.trans hBridge8
  have hInt11 : (39004504071908122272269215683819633780594891011876475724028119513363787929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2086367960412628751126245874008142718934547002328522631398806316265625 : Int) * (127780221003225112542025 : Int) * (132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961 : Int) = (266596559075573724486271584360556000337414869532238128425912595446530803523327055948875390625 : Int) * 39004504071908122272269215683819633780594891011876475724028119513363787929 * 3391341987221257156590409 := rfl
  have hBridge15 : (q11EdgeS004G024082F04LogP3 * (q11EdgeS004G024082F04LogY ^ 2)) = N3.frac (266596559075573724486271584360556000337414869532238128425912595446530803523327055948875390625) (132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (266596559075573724486271584360556000337414869532238128425912595446530803523327055948875390625 : Int) * 132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961 = (266596559075573724486271584360556000337414869532238128425912595446530803523327055948875390625 : Int) * 132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961 := rfl
  have hBridge19 : (q11EdgeS004G024082F04LogP3 * (q11EdgeS004G024082F04LogY ^ 2)) = q11EdgeS004G024082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 3 q11EdgeS004G024082F04LogP3 q11EdgeS004G024082F04LogP4 q11EdgeS004G024082F04LogP3_exact hBridge19
theorem q11EdgeS004G024082F04LogP5_exact : (q11EdgeS004G024082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F04LogP5 := by
  have hBridge1 : q11EdgeS004G024082F04LogP5 = N3.frac (34065767237376170122984236174275205742642543593906121502483643805896623140099336264145245263320565034498558603515625) (448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049) := rfl
  have hBridge2 : q11EdgeS004G024082F04LogP4 = N3.frac (266596559075573724486271584360556000337414869532238128425912595446530803523327055948875390625) (132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961) := rfl
  have hBridge3 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt4 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge8 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge10 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge9.trans hBridge8
  have hInt11 : (132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (266596559075573724486271584360556000337414869532238128425912595446530803523327055948875390625 : Int) * (127780221003225112542025 : Int) * (448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049 : Int) = (34065767237376170122984236174275205742642543593906121502483643805896623140099336264145245263320565034498558603515625 : Int) * 132277612349804507933445857787950187466295722476189827514667786723757102352284168647323270591372961 * 3391341987221257156590409 := rfl
  have hBridge15 : (q11EdgeS004G024082F04LogP4 * (q11EdgeS004G024082F04LogY ^ 2)) = N3.frac (34065767237376170122984236174275205742642543593906121502483643805896623140099336264145245263320565034498558603515625) (448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34065767237376170122984236174275205742642543593906121502483643805896623140099336264145245263320565034498558603515625 : Int) * 448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049 = (34065767237376170122984236174275205742642543593906121502483643805896623140099336264145245263320565034498558603515625 : Int) * 448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049 := rfl
  have hBridge19 : (q11EdgeS004G024082F04LogP4 * (q11EdgeS004G024082F04LogY ^ 2)) = q11EdgeS004G024082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 4 q11EdgeS004G024082F04LogP4 q11EdgeS004G024082F04LogP5 q11EdgeS004G024082F04LogP4_exact hBridge19
theorem q11EdgeS004G024082F04LogP6_exact : (q11EdgeS004G024082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F04LogP6 := by
  have hBridge1 : q11EdgeS004G024082F04LogP6 = N3.frac (4352931266236352411619489099481576851422353014136042230551266505220835144821427053725523023936177732768103320529548917612107711445556640625) (1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041) := rfl
  have hBridge2 : q11EdgeS004G024082F04LogP5 = N3.frac (34065767237376170122984236174275205742642543593906121502483643805896623140099336264145245263320565034498558603515625) (448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049) := rfl
  have hBridge3 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hInt4 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge8 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge10 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge9.trans hBridge8
  have hInt11 : (448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34065767237376170122984236174275205742642543593906121502483643805896623140099336264145245263320565034498558603515625 : Int) * (127780221003225112542025 : Int) * (1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041 : Int) = (4352931266236352411619489099481576851422353014136042230551266505220835144821427053725523023936177732768103320529548917612107711445556640625 : Int) * 448598620731269127385655654518675810917589975991187489474615953636109334245178313882110415020126300206376611352740834531049 * 3391341987221257156590409 := rfl
  have hBridge15 : (q11EdgeS004G024082F04LogP5 * (q11EdgeS004G024082F04LogY ^ 2)) = N3.frac (4352931266236352411619489099481576851422353014136042230551266505220835144821427053725523023936177732768103320529548917612107711445556640625) (1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4352931266236352411619489099481576851422353014136042230551266505220835144821427053725523023936177732768103320529548917612107711445556640625 : Int) * 1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041 = (4352931266236352411619489099481576851422353014136042230551266505220835144821427053725523023936177732768103320529548917612107711445556640625 : Int) * 1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041 := rfl
  have hBridge19 : (q11EdgeS004G024082F04LogP5 * (q11EdgeS004G024082F04LogY ^ 2)) = q11EdgeS004G024082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04LogY ^ 2) 5 q11EdgeS004G024082F04LogP5 q11EdgeS004G024082F04LogP6 q11EdgeS004G024082F04LogP5_exact hBridge19
def q11EdgeS004G024082F04LogPositive : QI := ⟨((2070202094735 : Rat) / 549755813888), ((4140404192011 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082F04LogPositive_exact : logPos q11EdgeS004G024082F04LogArgument q11EdgeS004G024082F04LogK = q11EdgeS004G024082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082F04LogArgument q11EdgeS004G024082F04LogK q11EdgeS004G024082F04LogDown q11EdgeS004G024082F04LogUp q11EdgeS004G024082F04LogY q11EdgeS004G024082F04LogH0 q11EdgeS004G024082F04LogP6 q11EdgeS004G024082F04LogPositive
    q11EdgeS004G024082F04LogDown_exact q11EdgeS004G024082F04LogUp_exact q11EdgeS004G024082F04LogY_exact q11EdgeS004G024082F04LogH0_exact q11EdgeS004G024082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F04LogDown = N3.frac (742048033821) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082F04LogUp = N3.frac (371024016911) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082F04LogY = N3.frac (-357463593955) (1841559661597) := rfl
  have hBridge7 : q11EdgeS004G024082F04LogH0 = N3.frac (314874028755987281307514027233245087228730436044665749880993243219537983082320944471256819586995395410495435126142074090912732) (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957) := rfl
  have hBridge8 : q11EdgeS004G024082F04LogP6 = N3.frac (4352931266236352411619489099481576851422353014136042230551266505220835144821427053725523023936177732768103320529548917612107711445556640625) (1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (742048033821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742048033820 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1841559661597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1841559661596 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-357463593955 : Int) * 1 < (0 : Int) * 1841559661597 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357463593954 rfl
  have hBridge16 : q11EdgeS004G024082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082F04LogY) = N3.frac (357463593955) (1841559661597) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-357463593955) (1841559661597))
  have hInt18 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-357463593955 : Int) * (314874028755987281307514027233245087228730436044665749880993243219537983082320944471256819586995395410495435126142074090912732 : Int) * (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 : Int) = (-112556001962205231300453555721371533938129452800420493859154958266327482507238433433465449925370412823472010767312294578475554586987735060 : Int) * 1841559661597 * 310878844166769505278259368581442336965889853361892930205908855869823768631908571520302517608947526043018991667449398330016957 := rfl
  have hBridge22 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0) = N3.frac (-112556001962205231300453555721371533938129452800420493859154958266327482507238433433465449925370412823472010767312294578475554586987735060) (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-112556001962205231300453555721371533938129452800420493859154958266327482507238433433465449925370412823472010767312294578475554586987735060 : Int) * (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 : Int) = (-225112003924410462600907111442743067876258905600840987718309916532654965014476866866930899850740825646944021534624589156951109173975470120 : Int) * 1 * 572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) = N3.frac (-225112003924410462600907111442743067876258905600840987718309916532654965014476866866930899850740825646944021534624589156951109173975470120) (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2801659254984975192946334581620905915753637551185501671288264509442976631188393704598882746147696106341897568967541365633032381181061349257928035649890802198477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (357463593955 : Int) * (4352931266236352411619489099481576851422353014136042230551266505220835144821427053725523023936177732768103320529548917612107711445556640625 : Int) * (2801659254984975192946334581620905915753637551185501671288264509442976631188393704598882746147696106341897568967541365633032381181061349257928035649890802198477 : Int) = (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875 : Int) * 1841559661597 * 1521351337895497290773205473156431312750854210567572650354347459385097379115262108940749254992542324759007523181413710545937287439929858811286109041 := rfl
  have hBridge32 : ((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) = N3.frac (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875) (2801659254984975192946334581620905915753637551185501671288264509442976631188393704598882746147696106341897568967541365633032381181061349257928035649890802198477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1841559661597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-357463593955 : Int) * (-357463593955 : Int) * (3391341987221257156590409 : Int) = (127780221003225112542025 : Int) * 1841559661597 * 1841559661597 := rfl
  have hBridge37 : (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) = N3.frac (127780221003225112542025) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082F04LogY ^ 2) = (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogY) := pow_two q11EdgeS004G024082F04LogY
  have hBridge39 : (q11EdgeS004G024082F04LogY ^ 2) = N3.frac (127780221003225112542025) (3391341987221257156590409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3391341987221257156590409 - (127780221003225112542025 : Int) * 1) * (3391341987221257156590409 : Int) = (3263561766218032044048384 : Int) * 1 * 3391341987221257156590409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2)) = N3.frac (3263561766218032044048384) (3391341987221257156590409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2801659254984975192946334581620905915753637551185501671288264509442976631188393704598882746147696106341897568967541365633032381181061349257928035649890802198477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3391341987221257156590409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2696097315160958614465450469299715351327952792936165548781009861024283114771465347856261104383342019642494412138368776449359135101083368555792256666973243441152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3263561766218032044048384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875 : Int) * 3391341987221257156590409 * (2696097315160958614465450469299715351327952792936165548781009861024283114771465347856261104383342019642494412138368776449359135101083368555792256666973243441152 : Int) = (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875 : Int) * 2801659254984975192946334581620905915753637551185501671288264509442976631188393704598882746147696106341897568967541365633032381181061349257928035649890802198477 * (3263561766218032044048384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))) = N3.frac (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875) (2696097315160958614465450469299715351327952792936165548781009861024283114771465347856261104383342019642494412138368776449359135101083368555792256666973243441152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2696097315160958614465450469299715351327952792936165548781009861024283114771465347856261104383342019642494412138368776449359135101083368555792256666973243441152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875 : Int) * (1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576 : Int) = (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875 : Int) * 1 * 2696097315160958614465450469299715351327952792936165548781009861024283114771465347856261104383342019642494412138368776449359135101083368555792256666973243441152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2)))) = N3.frac (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875) (1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G024082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G024082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G024082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((371024016911 : Int) * 1099511627776 - (742048033821 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G024082F04LogUp - q11EdgeS004G024082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (742048033821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (742048033821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (742048033821 : Int) = (1 : Int) * 1099511627776 * (742048033821 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082F04LogUp - q11EdgeS004G024082F04LogDown) / q11EdgeS004G024082F04LogDown) = N3.frac (1) (742048033821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-225112003924410462600907111442743067876258905600840987718309916532654965014476866866930899850740825646944021534624589156951109173975470120 : Int) * 1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576 - (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875 : Int) * 572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329) * (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) = (-122444488546844267393319832383466835433560213899853302938327532381579430362174861413928816660437184446753980518633200967782124644716866253103677689005325135500805 : Int) * 572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 * 1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) = N3.frac (-122444488546844267393319832383466835433560213899853302938327532381579430362174861413928816660437184446753980518633200967782124644716866253103677689005325135500805) (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-122444488546844267393319832383466835433560213899853302938327532381579430362174861413928816660437184446753980518633200967782124644716866253103677689005325135500805 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056) * (148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 : Int) = (559152861809187919554662324138253788333697081984201021620754627615167939464956136895606109440281640500845407778125458531506589990872989242338161365238068689898474188656336914231 : Int) * 311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) + ((q11EdgeS004G024082F04LogK : Rat) * L2.lo)) = N3.frac (559152861809187919554662324138253788333697081984201021620754627615167939464956136895606109440281640500845407778125458531506589990872989242338161365238068689898474188656336914231) (148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-225112003924410462600907111442743067876258905600840987718309916532654965014476866866930899850740825646944021534624589156951109173975470120 : Int) * 1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576 + (1556014454667935479527434075421630988619967362055796575032510425833252501814440221316592332248325582900929783545261889864604219155898765073328857421875 : Int) * 572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329) * (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) = (-122444487827965589336733640841792292588766697157428381668549514716559613627212205575657434412171526948027561218403640969871131527269717003078448225127393006594555 : Int) * 572501939061422547572930428126035843997072962089103497325340252145458106445804772625171976143000539639112398759352276748747284260191700329 * 1348048657580479307232725234649857675663976396468082774390504930512141557385732673928130552191671009821247206069184388224679567550541684277896128333486621720576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) = N3.frac (-122444487827965589336733640841792292588766697157428381668549514716559613627212205575657434412171526948027561218403640969871131527269717003078448225127393006594555) (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (742048033821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-122444487827965589336733640841792292588766697157428381668549514716559613627212205575657434412171526948027561218403640969871131527269717003078448225127393006594555 : Int) * 742048033821 + (1 : Int) * 311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056) * (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) = (-122444487827545940977452080133173584900031191661348819208065495967295134078619200963028473423187918678560275110745343046433985244128765827421259718229697016769019 : Int) * 311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 * 742048033821 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) + ((q11EdgeS004G024082F04LogUp - q11EdgeS004G024082F04LogDown) / q11EdgeS004G024082F04LogDown)) = N3.frac (-122444487827545940977452080133173584900031191661348819208065495967295134078619200963028473423187918678560275110745343046433985244128765827421259718229697016769019) (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-122444487827545940977452080133173584900031191661348819208065495967295134078619200963028473423187918678560275110745343046433985244128765827421259718229697016769019 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056) * (148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 : Int) = (559152862152176089423959422150081159384223500390558398896570738082978121563755318015806348352761942955916902049034536147702453728074675141959087197700703202390153396396268239049 : Int) * 311399239901090719970759529204117123078378547584127120884206638948304699756104247677398157556276003268708104601981593679900980104175129068194005645035409617453056 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) + ((q11EdgeS004G024082F04LogUp - q11EdgeS004G024082F04LogDown) / q11EdgeS004G024082F04LogDown)) + ((q11EdgeS004G024082F04LogK : Rat) * L2.hi)) = N3.frac (559152862152176089423959422150081159384223500390558398896570738082978121563755318015806348352761942955916902049034536147702453728074675141959087197700703202390153396396268239049) (148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4140404189470 : Int) * 148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 ≤ (559152861809187919554662324138253788333697081984201021620754627615167939464956136895606109440281640500845407778125458531506589990872989242338161365238068689898474188656336914231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141637656696509979022487736390810219323787590469611456232730650574382110014774367891837823952428540242266117507816789249322103520636987567607901199083735188249914823603709280256 rfl
  have hInt115 : (559152861809187919554662324138253788333697081984201021620754627615167939464956136895606109440281640500845407778125458531506589990872989242338161365238068689898474188656336914231 : Int) * 1099511627776 < ((4140404189470 : Int)+1) * 148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6849071924539291593452133110359520913628938033867128478442711656064085471344066860339489640613834973601928586115168796590152769882311495213489737307813739750085176396290719743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) + ((q11EdgeS004G024082F04LogK : Rat) * L2.lo))) = N3.frac (4140404189470) 1099511627776 := root129_rdn_cert (4140404189470 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4140404192011 : Int)-1) * 148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 < (559152862152176089423959422150081159384223500390558398896570738082978121563755318015806348352761942955916902049034536147702453728074675141959087197700703202390153396396268239049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104827920133412014472545247494711459951052906952730429159396754878709263681161899086774651537263264201327291998883271161107476305288471404434058291631869425995863848695076225023 rfl
  have hInt119 : (559152862152176089423959422150081159384223500390558398896570738082978121563755318015806348352761942955916902049034536147702453728074675141959087197700703202390153396396268239049 : Int) * 1099511627776 ≤ (4140404192011 : Int) * 148486728621049270615939869501169740237416528503478584711173362230446195486118434752177313593042375215868046093931958045912256290519299062821390936391548928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43658808487637256143394622006458280286363621550748155551776607351736931804956535665402662055779111014540754095048686884804779985230827658387332644759679502004136151304923774976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) + ((q11EdgeS004G024082F04LogUp - q11EdgeS004G024082F04LogDown) / q11EdgeS004G024082F04LogDown)) + ((q11EdgeS004G024082F04LogK : Rat) * L2.hi))) = N3.frac (4140404192011) 1099511627776 := root129_rup_cert (4140404192011 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082F04LogPositive.lo = N3.frac (2070202094735) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G024082F04LogPositive.hi = N3.frac (4140404192011) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4140404189470 : Int) * 549755813888 = (2070202094735 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) + ((q11EdgeS004G024082F04LogK : Rat) * L2.lo))) = q11EdgeS004G024082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4140404192011 : Int) * 1099511627776 = (4140404192011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082F04LogY * q11EdgeS004G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082F04LogY) * q11EdgeS004G024082F04LogP6) / ((1 : Rat) - (q11EdgeS004G024082F04LogY ^ 2))))) + ((q11EdgeS004G024082F04LogUp - q11EdgeS004G024082F04LogDown) / q11EdgeS004G024082F04LogDown)) + ((q11EdgeS004G024082F04LogK : Rat) * L2.hi))) = q11EdgeS004G024082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082F04LogValue : QI := ⟨((2070202094735 : Rat) / 549755813888), ((4140404192011 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082F04LogValue_exact : logI q11EdgeS004G024082F04LogArgument = q11EdgeS004G024082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082F04LogArgument q11EdgeS004G024082F04LogK q11EdgeS004G024082F04LogPositive q11EdgeS004G024082F04LogValue q11EdgeS004G024082F04LogK_exact q11EdgeS004G024082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F04LogArgument = N3.frac (1497422484885600372940852036238021641826386601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (1497422484885600372940852036238021641826386601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1497422484885600372940852036238021641826386600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F04LogPositive.lo = N3.frac (2070202094735) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G024082F04LogPositive.hi = N3.frac (4140404192011) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G024082F04LogValue.lo = N3.frac (2070202094735) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G024082F04LogValue.hi = N3.frac (4140404192011) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2070202094735 : Int) * 549755813888 = (2070202094735 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G024082F04LogPositive.lo = q11EdgeS004G024082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4140404192011 : Int) * 1099511627776 = (4140404192011 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G024082F04LogPositive.hi = q11EdgeS004G024082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082F04AtanMagnitude : Rat := ((38394521595326398407949 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082F04AtanReduced : Rat := ((4825266453950000000000 : Rat) / 38394521595326398407949)
def q11EdgeS004G024082F04AtanRatio : Rat := ((-19093455779526398407949 : Rat) / 158403352835255593631796)
def q11EdgeS004G024082F04AtanDown : Rat := ((-8283235593 : Rat) / 68719476736)
def q11EdgeS004G024082F04AtanUp : Rat := ((-132531769487 : Rat) / 1099511627776)
def q11EdgeS004G024082F04AtanIndex : Nat := 1
theorem q11EdgeS004G024082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082F04AtanArgument = q11EdgeS004G024082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082F04AtanArgument = N3.frac (38394521595326398407949) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (38394521595326398407949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38394521595326398407949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082F04AtanMagnitude = N3.frac (38394521595326398407949) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38394521595326398407949 : Int) * 4825266453950000000000 = (38394521595326398407949 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082F04AtanArgument = q11EdgeS004G024082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082F04AtanMagnitude = q11EdgeS004G024082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G024082F04AtanMagnitude = N3.frac (38394521595326398407949) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (38394521595326398407949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33569255141376398407948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (38394521595326398407949 : Int) = (4825266453950000000000 : Int) * 1 * (38394521595326398407949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082F04AtanMagnitude) = N3.frac (4825266453950000000000) (38394521595326398407949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082F04AtanReduced = N3.frac (4825266453950000000000) (38394521595326398407949) := rfl
  have hInt14 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 38394521595326398407949 = (4825266453950000000000 : Int) * 38394521595326398407949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082F04AtanMagnitude) = q11EdgeS004G024082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082F04AtanIndex_exact : atIdx q11EdgeS004G024082F04AtanReduced = q11EdgeS004G024082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G024082F04AtanReduced = N3.frac (4825266453950000000000) (38394521595326398407949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (38394521595326398407949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38394521595326398407948 rfl
  have hInt12 : (1 : Int) * 38394521595326398407949 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207610036273601592051 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (38394521595326398407949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38394521595326398407948 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4825266453950000000000 : Int) * 8 < (3 : Int) * 38394521595326398407949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76581433154379195223846 rfl
  have hBridge25 : q11EdgeS004G024082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G024082F04AtanIndex]
theorem q11EdgeS004G024082F04AtanRatio_exact : (q11EdgeS004G024082F04AtanReduced - (q11EdgeS004G024082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082F04AtanReduced * ((q11EdgeS004G024082F04AtanIndex : Rat) / 4)) = q11EdgeS004G024082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G024082F04AtanReduced = N3.frac (4825266453950000000000) (38394521595326398407949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G024082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G024082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153578086381305593631796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 4 - (1 : Int) * 38394521595326398407949) * (153578086381305593631796 : Int) = (-19093455779526398407949 : Int) * 38394521595326398407949 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082F04AtanReduced - ((q11EdgeS004G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-19093455779526398407949) (153578086381305593631796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (1 : Int) * (38394521595326398407949 : Int) = (1206316613487500000000 : Int) * 38394521595326398407949 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082F04AtanReduced * ((q11EdgeS004G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1206316613487500000000) (38394521595326398407949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 38394521595326398407949 + (1206316613487500000000 : Int) * 1) * (38394521595326398407949 : Int) = (39600838208813898407949 : Int) * 1 * 38394521595326398407949 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082F04AtanReduced * ((q11EdgeS004G024082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (39600838208813898407949) (38394521595326398407949) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (153578086381305593631796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38394521595326398407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158403352835255593631796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39600838208813898407949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-19093455779526398407949 : Int) * 38394521595326398407949 * (158403352835255593631796 : Int) = (-19093455779526398407949 : Int) * 153578086381305593631796 * (39600838208813898407949 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082F04AtanReduced - ((q11EdgeS004G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F04AtanReduced * ((q11EdgeS004G024082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-19093455779526398407949) (158403352835255593631796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082F04AtanRatio = N3.frac (-19093455779526398407949) (158403352835255593631796) := rfl
  have hInt35 : (158403352835255593631796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (158403352835255593631796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-19093455779526398407949 : Int) * 158403352835255593631796 = (-19093455779526398407949 : Int) * 158403352835255593631796 := rfl
  have hBridge38 : ((q11EdgeS004G024082F04AtanReduced - ((q11EdgeS004G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082F04AtanReduced * ((q11EdgeS004G024082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082F04AtanDown_exact : rdn q11EdgeS004G024082F04AtanRatio = q11EdgeS004G024082F04AtanDown := by
  have hBridge1 : q11EdgeS004G024082F04AtanRatio = N3.frac (-19093455779526398407949) (158403352835255593631796) := rfl
  have hInt2 : 0 < (158403352835255593631796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-132531769488 : Int) * 158403352835255593631796 ≤ (-19093455779526398407949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72280286885088331849024 rfl
  have hInt4 : (-19093455779526398407949 : Int) * 1099511627776 < ((-132531769488 : Int)+1) * 158403352835255593631796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86123065950167261782771 rfl
  have hBridge5 : (rdn q11EdgeS004G024082F04AtanRatio) = N3.frac (-132531769488) 1099511627776 := root129_rdn_cert (-132531769488 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132531769488 : Int) * 68719476736 = (-8283235593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082F04AtanRatio) = q11EdgeS004G024082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082F04AtanUp_exact : rup q11EdgeS004G024082F04AtanRatio = q11EdgeS004G024082F04AtanUp := by
  have hBridge1 : q11EdgeS004G024082F04AtanRatio = N3.frac (-19093455779526398407949) (158403352835255593631796) := rfl
  have hInt2 : 0 < (158403352835255593631796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-132531769487 : Int)-1) * 158403352835255593631796 < (-19093455779526398407949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72280286885088331849023 rfl
  have hInt4 : (-19093455779526398407949 : Int) * 1099511627776 ≤ (-132531769487 : Int) * 158403352835255593631796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86123065950167261782772 rfl
  have hBridge5 : (rup q11EdgeS004G024082F04AtanRatio) = N3.frac (-132531769487) 1099511627776 := root129_rup_cert (-132531769487 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082F04AtanUp = N3.frac (-132531769487) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132531769487 : Int) * 1099511627776 = (-132531769487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082F04AtanRatio) = q11EdgeS004G024082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082F04AtanH0 : Rat := ((899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557 : Rat) / (385 * 2 ^ 360))
def q11EdgeS004G024082F04AtanH1 : Rat := ((189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS004G024082F04AtanH2 : Rat := ((8025830727772511072069800979235786594812832487244488876401428644877 : Rat) / (385 * 2 ^ 216))
def q11EdgeS004G024082F04AtanH3 : Rat := ((242569056560392041263130845991274327708852071 : Rat) / (77 * 2 ^ 144))
def q11EdgeS004G024082F04AtanH4 : Rat := ((51328523384563818795815 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G024082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082F04AtanP1 : Rat := ((68611991889142061649 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G024082F04AtanP2 : Rat := ((4707605430995696053738872111434116599201 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G024082F04AtanP3 : Rat := ((322998185648757817023409405727022849049809718239629766142449 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G024082F04AtanP4 : Rat := ((22161548893940173199412782939156787678902906654647546924638024788323841673838401 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G024082F04AtanP5 : Rat := ((1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G024082F04AtanP6 : Rat := ((104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G024082F04AtanH6_exact : hsum (-q11EdgeS004G024082F04AtanDown ^ 2) 6 0 = q11EdgeS004G024082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge8 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (-68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082F04AtanH5_exact : hsum (-q11EdgeS004G024082F04AtanDown ^ 2) 5 1 = q11EdgeS004G024082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge8 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (-68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-68611991889142061649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH6)) = q11EdgeS004G024082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F04AtanDown ^ 2) 5 0 q11EdgeS004G024082F04AtanH6 q11EdgeS004G024082F04AtanH5 q11EdgeS004G024082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a00d9271f42b622 : q11EdgeS004G024082F04AtanH4 = N3.frac (51328523384563818795815) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanH4_exact : hsum (-q11EdgeS004G024082F04AtanDown ^ 2) 4 2 = q11EdgeS004G024082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge8 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (-68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F04AtanH4 = N3.frac (51328523384563818795815) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9a00d9271f42b622
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-68611991889142061649 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-68611991889142061649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH5) = N3.frac (-68611991889142061649) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-68611991889142061649 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51328523384563818795815 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH5)) = N3.frac (51328523384563818795815) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51328523384563818795815 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51328523384563818795815 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH5)) = q11EdgeS004G024082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F04AtanDown ^ 2) 4 1 q11EdgeS004G024082F04AtanH5 q11EdgeS004G024082F04AtanH4 q11EdgeS004G024082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f577cd4e96f5cbd3 : q11EdgeS004G024082F04AtanH3 = N3.frac (242569056560392041263130845991274327708852071) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanH3_exact : hsum (-q11EdgeS004G024082F04AtanDown ^ 2) 3 3 = q11EdgeS004G024082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge8 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (-68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F04AtanH3 = N3.frac (242569056560392041263130845991274327708852071) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f577cd4e96f5cbd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F04AtanH4 = N3.frac (51328523384563818795815) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9a00d9271f42b622
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-68611991889142061649 : Int) * (51328523384563818795815 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-391305803349259041966007858265378408133215 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH4) = N3.frac (-391305803349259041966007858265378408133215) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-391305803349259041966007858265378408133215 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (242569056560392041263130845991274327708852071 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH4)) = N3.frac (242569056560392041263130845991274327708852071) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (242569056560392041263130845991274327708852071 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (242569056560392041263130845991274327708852071 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH4)) = q11EdgeS004G024082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F04AtanDown ^ 2) 3 2 q11EdgeS004G024082F04AtanH4 q11EdgeS004G024082F04AtanH3 q11EdgeS004G024082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7754183ef6e35e16 : q11EdgeS004G024082F04AtanH2 = N3.frac (8025830727772511072069800979235786594812832487244488876401428644877) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanH2_exact : hsum (-q11EdgeS004G024082F04AtanDown ^ 2) 2 4 = q11EdgeS004G024082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge8 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (-68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F04AtanH2 = N3.frac (8025830727772511072069800979235786594812832487244488876401428644877) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7754183ef6e35e16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F04AtanH3 = N3.frac (242569056560392041263130845991274327708852071) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f577cd4e96f5cbd3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-68611991889142061649 : Int) * (242569056560392041263130845991274327708852071 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-16643146141278460733977430481367338748417971719558538036103325079 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH3) = N3.frac (-16643146141278460733977430481367338748417971719558538036103325079) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-16643146141278460733977430481367338748417971719558538036103325079 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8025830727772511072069800979235786594812832487244488876401428644877 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH3)) = N3.frac (8025830727772511072069800979235786594812832487244488876401428644877) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8025830727772511072069800979235786594812832487244488876401428644877 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8025830727772511072069800979235786594812832487244488876401428644877 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH3)) = q11EdgeS004G024082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F04AtanDown ^ 2) 2 3 q11EdgeS004G024082F04AtanH3 q11EdgeS004G024082F04AtanH2 q11EdgeS004G024082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2338af77650618b0 : q11EdgeS004G024082F04AtanH1 = N3.frac (189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanH1_exact : hsum (-q11EdgeS004G024082F04AtanDown ^ 2) 1 5 = q11EdgeS004G024082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge8 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (-68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F04AtanH1 = N3.frac (189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2338af77650618b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F04AtanH2 = N3.frac (8025830727772511072069800979235786594812832487244488876401428644877) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7754183ef6e35e16
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-68611991889142061649 : Int) * (8025830727772511072069800979235786594812832487244488876401428644877 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-550668232797554659461798112248939041032045042691405772577104269246256729541900062022173 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH2) = N3.frac (-550668232797554659461798112248939041032045042691405772577104269246256729541900062022173) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-550668232797554659461798112248939041032045042691405772577104269246256729541900062022173 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH2)) = N3.frac (189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH2)) = q11EdgeS004G024082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F04AtanDown ^ 2) 1 4 q11EdgeS004G024082F04AtanH2 q11EdgeS004G024082F04AtanH1 q11EdgeS004G024082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1620330143bfd851 : q11EdgeS004G024082F04AtanH0 = N3.frac (899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanH0_exact : hsum (-q11EdgeS004G024082F04AtanDown ^ 2) 0 6 = q11EdgeS004G024082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge8 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (-68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082F04AtanH0 = N3.frac (899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1620330143bfd851
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082F04AtanH1 = N3.frac (189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2338af77650618b0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-68611991889142061649 : Int) * (189817441319375193251436771199779206315579482928904653896847318296127636161199649394160041 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-4341250914740889998879392819586197493883757799845974170853429330167223692779783067683094849690354558464789203 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH1) = N3.frac (-4341250914740889998879392819586197493883757799845974170853429330167223692779783067683094849690354558464789203) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-4341250914740889998879392819586197493883757799845974170853429330167223692779783067683094849690354558464789203 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH1)) = N3.frac (899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082F04AtanDown ^ 2)) * q11EdgeS004G024082F04AtanH1)) = q11EdgeS004G024082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082F04AtanDown ^ 2) 0 5 q11EdgeS004G024082F04AtanH1 q11EdgeS004G024082F04AtanH0 q11EdgeS004G024082F04AtanH1_exact hBridge33
theorem q11EdgeS004G024082F04AtanP0_exact : (q11EdgeS004G024082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7dd9af071894254e : q11EdgeS004G024082F04AtanP1 = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanP1_exact : (q11EdgeS004G024082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G024082F04AtanP1 = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7dd9af071894254e
  have hBridge2 : q11EdgeS004G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge10 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (68611991889142061649 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F04AtanP0 * (q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68611991889142061649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (68611991889142061649 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F04AtanP0 * (q11EdgeS004G024082F04AtanDown ^ 2)) = q11EdgeS004G024082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04AtanDown ^ 2) 0 q11EdgeS004G024082F04AtanP0 q11EdgeS004G024082F04AtanP1 q11EdgeS004G024082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6efb4ffb12d048fa : q11EdgeS004G024082F04AtanP2 = N3.frac (4707605430995696053738872111434116599201) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanP2_exact : (q11EdgeS004G024082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G024082F04AtanP2 = N3.frac (4707605430995696053738872111434116599201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6efb4ffb12d048fa
  have hBridge2 : q11EdgeS004G024082F04AtanP1 = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7dd9af071894254e
  have hBridge3 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge10 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68611991889142061649 : Int) * (68611991889142061649 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (4707605430995696053738872111434116599201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F04AtanP1 * (q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (4707605430995696053738872111434116599201) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4707605430995696053738872111434116599201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (4707605430995696053738872111434116599201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F04AtanP1 * (q11EdgeS004G024082F04AtanDown ^ 2)) = q11EdgeS004G024082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04AtanDown ^ 2) 1 q11EdgeS004G024082F04AtanP1 q11EdgeS004G024082F04AtanP2 q11EdgeS004G024082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c33f53b445a24b6 : q11EdgeS004G024082F04AtanP3 = N3.frac (322998185648757817023409405727022849049809718239629766142449) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanP3_exact : (q11EdgeS004G024082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G024082F04AtanP3 = N3.frac (322998185648757817023409405727022849049809718239629766142449) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0c33f53b445a24b6
  have hBridge2 : q11EdgeS004G024082F04AtanP2 = N3.frac (4707605430995696053738872111434116599201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6efb4ffb12d048fa
  have hBridge3 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge10 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4707605430995696053738872111434116599201 : Int) * (68611991889142061649 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (322998185648757817023409405727022849049809718239629766142449 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F04AtanP2 * (q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (322998185648757817023409405727022849049809718239629766142449) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322998185648757817023409405727022849049809718239629766142449 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (322998185648757817023409405727022849049809718239629766142449 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F04AtanP2 * (q11EdgeS004G024082F04AtanDown ^ 2)) = q11EdgeS004G024082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04AtanDown ^ 2) 2 q11EdgeS004G024082F04AtanP2 q11EdgeS004G024082F04AtanP3 q11EdgeS004G024082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aacd0d8601f16794 : q11EdgeS004G024082F04AtanP4 = N3.frac (22161548893940173199412782939156787678902906654647546924638024788323841673838401) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanP4_exact : (q11EdgeS004G024082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G024082F04AtanP4 = N3.frac (22161548893940173199412782939156787678902906654647546924638024788323841673838401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_aacd0d8601f16794
  have hBridge2 : q11EdgeS004G024082F04AtanP3 = N3.frac (322998185648757817023409405727022849049809718239629766142449) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0c33f53b445a24b6
  have hBridge3 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge10 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322998185648757817023409405727022849049809718239629766142449 : Int) * (68611991889142061649 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (22161548893940173199412782939156787678902906654647546924638024788323841673838401 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F04AtanP3 * (q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (22161548893940173199412782939156787678902906654647546924638024788323841673838401) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22161548893940173199412782939156787678902906654647546924638024788323841673838401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (22161548893940173199412782939156787678902906654647546924638024788323841673838401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F04AtanP3 * (q11EdgeS004G024082F04AtanDown ^ 2)) = q11EdgeS004G024082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04AtanDown ^ 2) 3 q11EdgeS004G024082F04AtanP3 q11EdgeS004G024082F04AtanP4 q11EdgeS004G024082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c283e7a4b572d9c0 : q11EdgeS004G024082F04AtanP5 = N3.frac (1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanP5_exact : (q11EdgeS004G024082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G024082F04AtanP5 = N3.frac (1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c283e7a4b572d9c0
  have hBridge2 : q11EdgeS004G024082F04AtanP4 = N3.frac (22161548893940173199412782939156787678902906654647546924638024788323841673838401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_aacd0d8601f16794
  have hBridge3 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge10 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22161548893940173199412782939156787678902906654647546924638024788323841673838401 : Int) * (68611991889142061649 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F04AtanP4 * (q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F04AtanP4 * (q11EdgeS004G024082F04AtanDown ^ 2)) = q11EdgeS004G024082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04AtanDown ^ 2) 4 q11EdgeS004G024082F04AtanP4 q11EdgeS004G024082F04AtanP5 q11EdgeS004G024082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c57c968a802263e5 : q11EdgeS004G024082F04AtanP6 = N3.frac (104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanP6_exact : (q11EdgeS004G024082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G024082F04AtanP6 = N3.frac (104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c57c968a802263e5
  have hBridge2 : q11EdgeS004G024082F04AtanP5 = N3.frac (1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c283e7a4b572d9c0
  have hBridge3 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8283235593 : Int) * (-8283235593 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (68611991889142061649 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082F04AtanDown ^ 2) = (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanDown) := pow_two q11EdgeS004G024082F04AtanDown
  have hBridge10 : (q11EdgeS004G024082F04AtanDown ^ 2) = N3.frac (68611991889142061649) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1520548012961848390989632309696397282500197047734409443177263355067375323360252713802929892405583249 : Int) * (68611991889142061649 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082F04AtanP5 * (q11EdgeS004G024082F04AtanDown ^ 2)) = N3.frac (104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082F04AtanP5 * (q11EdgeS004G024082F04AtanDown ^ 2)) = q11EdgeS004G024082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082F04AtanDown ^ 2) 5 q11EdgeS004G024082F04AtanP5 q11EdgeS004G024082F04AtanP6 q11EdgeS004G024082F04AtanP5_exact hBridge19
def q11EdgeS004G024082F04AtanSeries : QI := ⟨((-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753 : Rat) / (5005 * 2 ^ 468)), ((-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS004G024082F04AtanShifted : QI := ⟨((45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791 : Rat) / (477313995361328125 * 2 ^ 468)), ((45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G024082F04AtanPositive : QI := ⟨((525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743 : Rat) / (477313995361328125 * 2 ^ 468)), ((525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G024082F04AtanValue : QI := ⟨((198705923349 : Rat) / 137438953472), ((794823693397 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_95f7190ed300b8b6 : q11EdgeS004G024082F04AtanSeries.lo = N3.frac (-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db872d869276add4 : q11EdgeS004G024082F04AtanSeries.hi = N3.frac (-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanSeries_exact : atser q11EdgeS004G024082F04AtanRatio = q11EdgeS004G024082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082F04AtanRatio q11EdgeS004G024082F04AtanDown q11EdgeS004G024082F04AtanUp q11EdgeS004G024082F04AtanH0 q11EdgeS004G024082F04AtanP6 q11EdgeS004G024082F04AtanSeries
    q11EdgeS004G024082F04AtanDown_exact q11EdgeS004G024082F04AtanUp_exact q11EdgeS004G024082F04AtanH0_exact q11EdgeS004G024082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F04AtanDown = N3.frac (-8283235593) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G024082F04AtanUp = N3.frac (-132531769487) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082F04AtanH0 = N3.frac (899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_1620330143bfd851
  have hBridge7 : q11EdgeS004G024082F04AtanP6 = N3.frac (104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c57c968a802263e5
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-8283235593 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8283235592 rfl
  have hBridge11 : q11EdgeS004G024082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-8283235593 : Int) * (899847643453184902738570636944308558045754023529857176051453594709733250976344467665841019528445596108830176557 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (-7453650028528594615574371473881777406779096250225472458875867615087458968022858495598331963237428637652764420049416593301 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanH0) = N3.frac (-7453650028528594615574371473881777406779096250225472458875867615087458968022858495598331963237428637652764420049416593301) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082F04AtanDown) = N3.frac (8283235593) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8283235593) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8283235593 : Int) * (104327827932389420227133386272493530307244310367366143376909481626638616566440555268975329843747089860248797094159717601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (864171977669947643162025409530936007103190297381706144482757832548952525691419856722660140800641023220582231925778745259431772393 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082F04AtanDown) * q11EdgeS004G024082F04AtanP6) = N3.frac (864171977669947643162025409530936007103190297381706144482757832548952525691419856722660140800641023220582231925778745259431772393) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (864171977669947643162025409530936007103190297381706144482757832548952525691419856722660140800641023220582231925778745259431772393 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (864171977669947643162025409530936007103190297381706144482757832548952525691419856722660140800641023220582231925778745259431772393 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082F04AtanDown) * q11EdgeS004G024082F04AtanP6) / (13 : Rat)) = N3.frac (864171977669947643162025409530936007103190297381706144482757832548952525691419856722660140800641023220582231925778745259431772393) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-7453650028528594615574371473881777406779096250225472458875867615087458968022858495598331963237428637652764420049416593301 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (864171977669947643162025409530936007103190297381706144482757832548952525691419856722660140800641023220582231925778745259431772393 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanH0) - (((-q11EdgeS004G024082F04AtanDown) * q11EdgeS004G024082F04AtanP6) / (13 : Rat))) = N3.frac (-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-7453650028528594615574371473881777406779096250225472458875867615087458968022858495598331963237428637652764420049416593301 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (864171977669947643162025409530936007103190297381706144482757832548952525691419856722660140800641023220582231925778745259431772393 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (-457585271906596824607974501593374273202393340213645055215541893949293620746089399944047714824309681710090036247048164047826326167239012839285143 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanH0) + (((-q11EdgeS004G024082F04AtanDown) * q11EdgeS004G024082F04AtanP6) / (13 : Rat))) = N3.frac (-457585271906596824607974501593374273202393340213645055215541893949293620746089399944047714824309681710090036247048164047826326167239012839285143) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-132531769487 : Int) * 68719476736 - (-8283235593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G024082F04AtanUp - q11EdgeS004G024082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-457585271906596824607974501593374273202393340213645055215541893949293620746089399944047714824309681710090036247048164047826326167239012839285143 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanH0) + (((-q11EdgeS004G024082F04AtanDown) * q11EdgeS004G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F04AtanUp - q11EdgeS004G024082F04AtanDown)) = N3.frac (-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082F04AtanSeries.lo = N3.frac (-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95f7190ed300b8b6
  have hBridge53 : q11EdgeS004G024082F04AtanSeries.hi = N3.frac (-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_db872d869276add4
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanH0) - (((-q11EdgeS004G024082F04AtanDown) * q11EdgeS004G024082F04AtanP6) / (13 : Rat))) = q11EdgeS004G024082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082F04AtanDown * q11EdgeS004G024082F04AtanH0) + (((-q11EdgeS004G024082F04AtanDown) * q11EdgeS004G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G024082F04AtanUp - q11EdgeS004G024082F04AtanDown)) = q11EdgeS004G024082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6f52ebc7a1fbc6b5 : q11EdgeS004G024082F04AtanShifted.lo = N3.frac (45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4dce59ab6ad510a : q11EdgeS004G024082F04AtanShifted.hi = N3.frac (45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanShifted_exact : atanS q11EdgeS004G024082F04AtanReduced = q11EdgeS004G024082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082F04AtanReduced q11EdgeS004G024082F04AtanRatio q11EdgeS004G024082F04AtanIndex q11EdgeS004G024082F04AtanSeries q11EdgeS004G024082F04AtanShifted
    q11EdgeS004G024082F04AtanIndex_exact q11EdgeS004G024082F04AtanRatio_exact q11EdgeS004G024082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082F04AtanSeries.lo = N3.frac (-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95f7190ed300b8b6
  have hBridge9 : q11EdgeS004G024082F04AtanSeries.hi = N3.frac (-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_db872d869276add4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (-457585271907262237030780361278609032767732160939114511744525807680545344277152093388830108113986130018506529834928012366409175801088775304027753 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G024082F04AtanSeries.lo) = N3.frac (45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (-457585271903127521653205832000326782454484306729720213324977903459611558170845355032655925763480913734452231599953803295110869947988008924307863 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G024082F04AtanSeries.hi) = N3.frac (45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082F04AtanShifted.lo = N3.frac (45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6f52ebc7a1fbc6b5
  have hBridge21 : q11EdgeS004G024082F04AtanShifted.hi = N3.frac (45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4dce59ab6ad510a
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G024082F04AtanSeries.lo) = q11EdgeS004G024082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G024082F04AtanSeries.hi) = q11EdgeS004G024082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_51e4bc2f04625250 : q11EdgeS004G024082F04AtanPositive.lo = N3.frac (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00065de9321dd1dd : q11EdgeS004G024082F04AtanPositive.hi = N3.frac (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082F04AtanPositive_exact : atanP q11EdgeS004G024082F04AtanMagnitude = q11EdgeS004G024082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082F04AtanMagnitude q11EdgeS004G024082F04AtanReduced q11EdgeS004G024082F04AtanShifted q11EdgeS004G024082F04AtanPositive
    q11EdgeS004G024082F04AtanReduced_exact q11EdgeS004G024082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F04AtanMagnitude = N3.frac (38394521595326398407949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (38394521595326398407949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33569255141376398407948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082F04AtanShifted.lo = N3.frac (45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6f52ebc7a1fbc6b5
  have hBridge24 : q11EdgeS004G024082F04AtanShifted.hi = N3.frac (45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e4dce59ab6ad510a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (45480287344901655567511351407897448493072831971679316837965870345302518566210375625701399056472216530111474084074390308512588167530053252781882624469719324697 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F04AtanShifted.hi) = N3.frac (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (45480287344507338380659505937814800871459999110846547389865009111247125444270930676951330110353395611459927973160303502219296933239220147762679617328831522791 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F04AtanShifted.lo) = N3.frac (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082F04AtanPositive.lo = N3.frac (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51e4bc2f04625250
  have hBridge46 : q11EdgeS004G024082F04AtanPositive.hi = N3.frac (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_00065de9321dd1dd
  have hInt47 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082F04AtanShifted.hi) = q11EdgeS004G024082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082F04AtanShifted.lo) = q11EdgeS004G024082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082F04AtanValue_exact : atanI q11EdgeS004G024082F04AtanArgument = q11EdgeS004G024082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082F04AtanArgument q11EdgeS004G024082F04AtanMagnitude q11EdgeS004G024082F04AtanPositive q11EdgeS004G024082F04AtanValue
    q11EdgeS004G024082F04AtanMagnitude_exact q11EdgeS004G024082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F04AtanArgument = N3.frac (38394521595326398407949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (38394521595326398407949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38394521595326398407949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082F04AtanPositive.lo = N3.frac (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_51e4bc2f04625250
  have hBridge10 : q11EdgeS004G024082F04AtanPositive.hi = N3.frac (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_00065de9321dd1dd
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1589647386792 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185342225161881081334127907227215753362437380161831309490130850374246754764168046047349123114857793782436893750466135552839329729256884257810098428391161069568 rfl
  have hInt13 : (525948369602160201517223211388708067487553273209729610506329801363380351374002257346195001289081013794938022629330878471592915679178327944197048665986412832743 : Int) * 1099511627776 < ((1589647386792 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 178440556348070167385808658620730516081560120862171379680754994315663208936587614577409497767380870780724748313470086502894738385864751070189901571608838930431 rfl
  have hBridge14 : (rdn q11EdgeS004G024082F04AtanPositive.lo) = N3.frac (1589647386792) 1099511627776 := root129_rdn_cert (1589647386792 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1589647386794 : Int)-1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) < (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 255115777627372581648812400182916710477995152056109621719873541025980679379939739719418774882893174436140571766463284534269296800687294188661044366461594763263 rfl
  have hInt17 : (525948369602554518705893970766340471352765788899802111301650650102555757941796131518394620053703613016713361844656158600702015123788842159494922013702908811289 : Int) * 1099511627776 ≤ (1589647386794 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 108667003882578667071124165665029558966002348967893067451012303663929284320815920905339845999345490127021070297472937521464771314434341139338955633538405236736 rfl
  have hBridge18 : (rup q11EdgeS004G024082F04AtanPositive.hi) = N3.frac (1589647386794) 1099511627776 := root129_rup_cert (1589647386794 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082F04AtanValue.lo = N3.frac (198705923349) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G024082F04AtanValue.hi = N3.frac (794823693397) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1589647386792 : Int) * 137438953472 = (198705923349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082F04AtanPositive.lo) = q11EdgeS004G024082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1589647386794 : Int) * 549755813888 = (794823693397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082F04AtanPositive.hi) = q11EdgeS004G024082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082F04 : EV := ⟨⟨((7632446532553 : Rat) / 1099511627776), ((954055817605 : Rat) / 137438953472)⟩, ⟨((2070202094735 : Rat) / 1099511627776), ((4140404192011 : Rat) / 2199023255552)⟩, ⟨((198705923349 : Rat) / 137438953472), ((794823693397 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G024082F04AtU_exact : edge q11EdgeS004G024082F04U q11EdgeS004G024082Y = q11EdgeS004G024082F04 := by
  refine q11Edge082_exact q11EdgeS004G024082F04U q11EdgeS004G024082Y q11EdgeS004G024082F04LogArgument q11EdgeS004G024082F04AtanArgument q11EdgeS004G024082F04LogValue q11EdgeS004G024082F04AtanValue q11EdgeS004G024082F04
    q11EdgeS004G024082F04LogArgument_exact q11EdgeS004G024082F04AtanArgument_exact q11EdgeS004G024082F04LogValue_exact q11EdgeS004G024082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082F04U = N3.frac (38394521595326398407949) (5887976825446319005000) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (5887976825446319005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887976825446319004999 rfl
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (38394521595326398407949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38394521595326398407949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082F04LogValue.lo = N3.frac (2070202094735) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G024082F04LogValue.hi = N3.frac (4140404192011) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2070202094735 : Int) * (1099511627776 : Int) = (2070202094735 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.lo) = N3.frac (2070202094735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4140404192011 : Int) * (2199023255552 : Int) = (4140404192011 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.hi) = N3.frac (4140404192011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082F04AtanValue.lo = N3.frac (198705923349) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G024082F04AtanValue.hi = N3.frac (794823693397) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2070202094735 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (970690466959 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.lo) - (1 : Rat)) = N3.frac (970690466959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38394521595326398407949 : Int) * (970690466959 : Int) * (6473898983653847226894914682880000 : Int) = (37269196096034791302631688987457091 : Int) * 5887976825446319005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.lo) - (1 : Rat))) = N3.frac (37269196096034791302631688987457091) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1264433395244892036502913024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (198705923349 : Int) * (1264433395244892036502913024 : Int) = (1498139103339202716060234375 : Int) * 1177595365089263801 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082F04AtanValue.lo) = N3.frac (1498139103339202716060234375) (1264433395244892036502913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1264433395244892036502913024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((37269196096034791302631688987457091 : Int) * 1264433395244892036502913024 + (1498139103339202716060234375 : Int) * 6473898983653847226894914682880000) * (6473898983653847226894914682880000 : Int) = (44939668305131509208860088987457091 : Int) * 6473898983653847226894914682880000 * 1264433395244892036502913024 := rfl
  have hBridge57 : ((q11EdgeS004G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F04AtanValue.lo)) = N3.frac (44939668305131509208860088987457091) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4140404192011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1941380936459 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.hi) - (1 : Rat)) = N3.frac (1941380936459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38394521595326398407949 : Int) * (1941380936459 : Int) * (12947797967307694453789829365760000 : Int) = (74538392289630061978987756329512591 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.hi) - (1 : Rat))) = N3.frac (74538392289630061978987756329512591) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (794823693397 : Int) * (5057733580979568146011652096 : Int) = (5992556413364350343075234375 : Int) * 1177595365089263801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082F04AtanValue.hi) = N3.frac (5992556413364350343075234375) (5057733580979568146011652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((74538392289630061978987756329512591 : Int) * 5057733580979568146011652096 + (5992556413364350343075234375 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (89879336707842798857260356329512591 : Int) * 12947797967307694453789829365760000 * 5057733580979568146011652096 := rfl
  have hBridge77 : ((q11EdgeS004G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F04AtanValue.hi)) = N3.frac (89879336707842798857260356329512591) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6473898983653847226894914682880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7632446532553 : Int) * 6473898983653847226894914682880000 ≤ (44939668305131509208860088987457091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1463650648804187782934180571119616 rfl
  have hInt80 : (44939668305131509208860088987457091 : Int) * 1099511627776 < ((7632446532553 : Int)+1) * 6473898983653847226894914682880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010248334849659443960734111760383 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F04AtanValue.lo))) = N3.frac (7632446532553) 1099511627776 := root129_rdn_cert (7632446532553 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7632446540840 : Int)-1) * 12947797967307694453789829365760000 < (89879336707842798857260356329512591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7576573289558387081200250824687615 rfl
  have hInt84 : (89879336707842798857260356329512591 : Int) * 1099511627776 ≤ (7632446540840 : Int) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5371224677749307372589578541072384 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F04AtanValue.hi))) = N3.frac (7632446540840) 1099511627776 := root129_rup_cert (7632446540840 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082F04.g.lo = N3.frac (7632446532553) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7632446532553 : Int) * 1099511627776 = (7632446532553 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F04AtanValue.lo))) = q11EdgeS004G024082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082F04.g.hi = N3.frac (954055817605) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7632446540840 : Int) * 137438953472 = (954055817605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082F04AtanValue.hi))) = q11EdgeS004G024082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082F04.l.lo = N3.frac (2070202094735) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2070202094735 : Int) * 1099511627776 = (2070202094735 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.lo) = q11EdgeS004G024082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082F04.l.hi = N3.frac (4140404192011) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4140404192011 : Int) * 2199023255552 = (4140404192011 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082F04LogValue.hi) = q11EdgeS004G024082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082F04.a.lo = N3.frac (198705923349) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (198705923349 : Int) * 137438953472 = (198705923349 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G024082F04AtanValue.lo = q11EdgeS004G024082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082F04.a.hi = N3.frac (794823693397) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (794823693397 : Int) * 549755813888 = (794823693397 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G024082F04AtanValue.hi = q11EdgeS004G024082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082F04_exact : edge (q11EdgeS004G024082X + frequencyEdge 4) q11EdgeS004G024082Y = q11EdgeS004G024082F04 := by
  rw [q11EdgeS004G024082F04U_exact]
  exact q11EdgeS004G024082F04AtU_exact

end Li2Lean.P0.Q11Data
end
