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
def q11EdgeS004G024082P02U : Rat := ((8954637468094803382949 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082P02LogArgument : Rat := ((103468728536622518344708023147682574743936601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082P02AtanArgument : Rat := ((8954637468094803382949 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082P02U_exact : q11EdgeS004G024082X - pinnedEdge 2 = q11EdgeS004G024082P02U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 32 - (16 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (8954637468094803382949 : Int) * 5887976825446319005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G024082X - pinnedEdge 2) = N3.frac (8954637468094803382949) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082P02U = N3.frac (8954637468094803382949) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8954637468094803382949 : Int) * 5887976825446319005000 = (8954637468094803382949 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X - pinnedEdge 2) = q11EdgeS004G024082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082P02LogArgument_exact : q11EdgeS004G024082P02U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082P02LogArgument := by
  have hBridge1 : q11EdgeS004G024082P02U = N3.frac (8954637468094803382949) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8954637468094803382949 : Int) * (8954637468094803382949 : Int) * (34668271096992912541193318904224190025000000 : Int) = (80185532185007310874105523147682574743936601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082P02U * q11EdgeS004G024082P02U) = N3.frac (80185532185007310874105523147682574743936601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02U ^ 2) = (q11EdgeS004G024082P02U * q11EdgeS004G024082P02U) := pow_two q11EdgeS004G024082P02U
  have hBridge8 : (q11EdgeS004G024082P02U ^ 2) = N3.frac (80185532185007310874105523147682574743936601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((80185532185007310874105523147682574743936601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (103468728536622518344708023147682574743936601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082P02U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (103468728536622518344708023147682574743936601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082P02LogArgument = N3.frac (103468728536622518344708023147682574743936601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103468728536622518344708023147682574743936601 : Int) * 34668271096992912541193318904224190025000000 = (103468728536622518344708023147682574743936601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082P02U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082P02AtanArgument_exact : q11EdgeS004G024082P02U / q11EdgeS004G024082Y = q11EdgeS004G024082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G024082P02U = N3.frac (8954637468094803382949) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8954637468094803382949 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (8954637468094803382949 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082P02U / q11EdgeS004G024082Y) = N3.frac (8954637468094803382949) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082P02AtanArgument = N3.frac (8954637468094803382949) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8954637468094803382949 : Int) * 4825266453950000000000 = (8954637468094803382949 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082P02U / q11EdgeS004G024082Y) = q11EdgeS004G024082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082P02LogK : Int := 2
def q11EdgeS004G024082P02LogDown : Rat := ((410191605095 : Rat) / 549755813888)
def q11EdgeS004G024082P02LogUp : Rat := ((820383210191 : Rat) / 1099511627776)
def q11EdgeS004G024082P02LogY : Rat := ((-139564208793 : Rat) / 959947418983)
theorem q11EdgeS004G024082P02LogK_exact : logRed q11EdgeS004G024082P02LogArgument = q11EdgeS004G024082P02LogK := by
  have hBridge1 : q11EdgeS004G024082P02LogArgument = N3.frac (103468728536622518344708023147682574743936601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13331619559875377571593146000728200129623401 : Int) * 103468728536622518344708023147682574743936601 + (-39788708278386589152766223067711263557188254 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082P02LogArgument.num = (103468728536622518344708023147682574743936601 : Int) ∧ q11EdgeS004G024082P02LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (13331619559875377571593146000728200129623401) (-39788708278386589152766223067711263557188254) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 103468728536622518344708023147682574743936601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (103468728536622518344708023147682574743936601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 103468728536622518344708023147682574743936601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (103468728536622518344708023147682574743936601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (103468728536622518344708023147682574743936601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082P02LogArgument / pow2z (2 : Int)) = N3.frac (103468728536622518344708023147682574743936601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (138673084387971650164773275616896760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138673084387971650164773275616896760099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (103468728536622518344708023147682574743936601 : Int) * 3 ≤ (4 : Int) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244286151942019045624969033024539316168190197 rfl
  have hBridge42 : (q11EdgeS004G024082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (138673084387971650164773275616896760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138673084387971650164773275616896760099999999 rfl
  have hInt45 : (2 : Int) * 138673084387971650164773275616896760100000000 ≤ (103468728536622518344708023147682574743936601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33060016833924254704577518209254204031809803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G024082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 103468728536622518344708023147682574743936601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G024082P02LogDown_exact : rdn (q11EdgeS004G024082P02LogArgument / pow2z q11EdgeS004G024082P02LogK) = q11EdgeS004G024082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogArgument = N3.frac (103468728536622518344708023147682574743936601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103468728536622518344708023147682574743936601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (103468728536622518344708023147682574743936601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P02LogArgument / pow2z q11EdgeS004G024082P02LogK) = N3.frac (103468728536622518344708023147682574743936601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138673084387971650164773275616896760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (820383210190 : Int) * 138673084387971650164773275616896760100000000 ≤ (103468728536622518344708023147682574743936601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61933789557997302444138342208213132654629376 rfl
  have hInt18 : (103468728536622518344708023147682574743936601 : Int) * 1099511627776 < ((820383210190 : Int)+1) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76739294829974347720634933408683627445370623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082P02LogArgument / pow2z q11EdgeS004G024082P02LogK)) = N3.frac (820383210190) 1099511627776 := root129_rdn_cert (820383210190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P02LogDown = N3.frac (410191605095) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820383210190 : Int) * 549755813888 = (410191605095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082P02LogArgument / pow2z q11EdgeS004G024082P02LogK)) = q11EdgeS004G024082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P02LogUp_exact : rup (q11EdgeS004G024082P02LogArgument / pow2z q11EdgeS004G024082P02LogK) = q11EdgeS004G024082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G024082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogArgument = N3.frac (103468728536622518344708023147682574743936601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138673084387971650164773275616896760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103468728536622518344708023147682574743936601 : Int) * 1 * (138673084387971650164773275616896760100000000 : Int) = (103468728536622518344708023147682574743936601 : Int) * 34668271096992912541193318904224190025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P02LogArgument / pow2z q11EdgeS004G024082P02LogK) = N3.frac (103468728536622518344708023147682574743936601) (138673084387971650164773275616896760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (138673084387971650164773275616896760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((820383210191 : Int)-1) * 138673084387971650164773275616896760100000000 < (103468728536622518344708023147682574743936601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61933789557997302444138342208213132654629375 rfl
  have hInt18 : (103468728536622518344708023147682574743936601 : Int) * 1099511627776 ≤ (820383210191 : Int) * 138673084387971650164773275616896760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76739294829974347720634933408683627445370624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082P02LogArgument / pow2z q11EdgeS004G024082P02LogK)) = N3.frac (820383210191) 1099511627776 := root129_rup_cert (820383210191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P02LogUp = N3.frac (820383210191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820383210191 : Int) * 1099511627776 = (820383210191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082P02LogArgument / pow2z q11EdgeS004G024082P02LogK)) = q11EdgeS004G024082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P02LogY_exact : logCoordinate q11EdgeS004G024082P02LogDown = q11EdgeS004G024082P02LogY := by
  have hBridge1 : q11EdgeS004G024082P02LogDown = N3.frac (410191605095) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((410191605095 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-139564208793 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082P02LogDown - (1 : Rat)) = N3.frac (-139564208793) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((410191605095 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959947418983 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082P02LogDown + (1 : Rat)) = N3.frac (959947418983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-139564208793 : Int) * 549755813888 * (959947418983 : Int) = (-139564208793 : Int) * 549755813888 * (959947418983 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082P02LogDown - (1 : Rat)) / (q11EdgeS004G024082P02LogDown + (1 : Rat))) = N3.frac (-139564208793) (959947418983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082P02LogDown = ((q11EdgeS004G024082P02LogDown - (1 : Rat)) / (q11EdgeS004G024082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082P02LogDown = N3.frac (-139564208793) (959947418983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt23 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-139564208793 : Int) * 959947418983 = (-139564208793 : Int) * 959947418983 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082P02LogDown = q11EdgeS004G024082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082P02LogH0 : Rat := ((36806583132426157153791431061462722020907399734519905580238074247351599281361227985592323089752969918828029211088733438804 : Rat) / 36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695)
def q11EdgeS004G024082P02LogH1 : Rat := ((40169741362270756463039615560721201096825558003840306916204342512411471064601320708043715844315223 : Rat) / 118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765)
def q11EdgeS004G024082P02LogH2 : Rat := ((8739637797623925178971777352422903481794551246764857715209280939685507744 : Rat) / 43037532238966006260757794185760518628512682463925703043184738108455176295)
def q11EdgeS004G024082P02LogH3 : Rat := ((1356712266574512144917552913697075890967025973553 : Rat) / 9340765434141362501412530380530896927129054850731)
def q11EdgeS004G024082P02LogH4 : Rat := ((10311793034717501722948820 : Rat) / 91228405674000211526674611)
def q11EdgeS004G024082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P02LogP1 : Rat := ((19478168376016098516849 : Rat) / 921499047212123348754289)
def q11EdgeS004G024082P02LogP2 : Rat := ((379399043284433616619577649096692737536888801 : Rat) / 849160494012851136492048216411899720648095895521)
def q11EdgeS004G024082P02LogP3 : Rat := ((7389998446793617806201574321988197723687142494732170715121937908049 : Rat) / 782500586163018295650141712468373065972957862980467328057904329244639569)
def q11EdgeS004G024082P02LogP4 : Rat := ((143943634045143532965895792526242956807670937810931835122977545688395362554926258639217601 : Rat) / 721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441)
def q11EdgeS004G024082P02LogP5 : Rat := ((2803758340586948999215206945688197571742271905597991007828824218709915445108732514086269013243441952361875859249 : Rat) / 664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449)
def q11EdgeS004G024082P02LogP6 : Rat := ((54612077043612083625724956026812769195142495130521179668381580913798465358143638372154587894602188157436035024070550023489366378986401 : Rat) / 612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761)
theorem q11EdgeS004G024082P02LogH6_exact : hsum (q11EdgeS004G024082P02LogY ^ 2) 6 0 = q11EdgeS004G024082P02LogH6 := by
  have hBridge1 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt2 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge6 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge8 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082P02LogH5_exact : hsum (q11EdgeS004G024082P02LogY ^ 2) 5 1 = q11EdgeS004G024082P02LogH5 := by
  have hBridge1 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt2 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge6 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge8 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19478168376016098516849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 921499047212123348754289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH6)) = q11EdgeS004G024082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 5 0 q11EdgeS004G024082P02LogH6 q11EdgeS004G024082P02LogH5 q11EdgeS004G024082P02LogH6_exact hBridge32
theorem q11EdgeS004G024082P02LogH4_exact : hsum (q11EdgeS004G024082P02LogY ^ 2) 4 2 = q11EdgeS004G024082P02LogH4 := by
  have hBridge1 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt2 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge6 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge8 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogH4 = N3.frac (10311793034717501722948820) (91228405674000211526674611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10136489519333356836297179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19478168376016098516849 : Int) * (1 : Int) * (10136489519333356836297179 : Int) = (19478168376016098516849 : Int) * 921499047212123348754289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH5) = N3.frac (19478168376016098516849) (10136489519333356836297179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10136489519333356836297179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91228405674000211526674611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10136489519333356836297179 + (19478168376016098516849 : Int) * 9) * (91228405674000211526674611 : Int) = (10311793034717501722948820 : Int) * 9 * 10136489519333356836297179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH5)) = N3.frac (10311793034717501722948820) (91228405674000211526674611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91228405674000211526674611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91228405674000211526674611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10311793034717501722948820 : Int) * 91228405674000211526674611 = (10311793034717501722948820 : Int) * 91228405674000211526674611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH5)) = q11EdgeS004G024082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 4 1 q11EdgeS004G024082P02LogH5 q11EdgeS004G024082P02LogH4 q11EdgeS004G024082P02LogH5_exact hBridge32
theorem q11EdgeS004G024082P02LogH3_exact : hsum (q11EdgeS004G024082P02LogY ^ 2) 3 3 = q11EdgeS004G024082P02LogH3 := by
  have hBridge1 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt2 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge6 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge8 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogH3 = N3.frac (1356712266574512144917552913697075890967025973553) (9340765434141362501412530380530896927129054850731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P02LogH4 = N3.frac (10311793034717501722948820) (91228405674000211526674611) := rfl
  have hInt19 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91228405674000211526674611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9340765434141362501412530380530896927129054850731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19478168376016098516849 : Int) * (10311793034717501722948820 : Int) * (9340765434141362501412530380530896927129054850731 : Int) = (22317204554317501858620002192662044234303852020 : Int) * 921499047212123348754289 * 91228405674000211526674611 := rfl
  have hBridge23 : ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH4) = N3.frac (22317204554317501858620002192662044234303852020) (9340765434141362501412530380530896927129054850731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9340765434141362501412530380530896927129054850731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9340765434141362501412530380530896927129054850731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9340765434141362501412530380530896927129054850731 + (22317204554317501858620002192662044234303852020 : Int) * 7) * (9340765434141362501412530380530896927129054850731 : Int) = (1356712266574512144917552913697075890967025973553 : Int) * 7 * 9340765434141362501412530380530896927129054850731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH4)) = N3.frac (1356712266574512144917552913697075890967025973553) (9340765434141362501412530380530896927129054850731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9340765434141362501412530380530896927129054850731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9340765434141362501412530380530896927129054850731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1356712266574512144917552913697075890967025973553 : Int) * 9340765434141362501412530380530896927129054850731 = (1356712266574512144917552913697075890967025973553 : Int) * 9340765434141362501412530380530896927129054850731 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH4)) = q11EdgeS004G024082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 3 2 q11EdgeS004G024082P02LogH4 q11EdgeS004G024082P02LogH3 q11EdgeS004G024082P02LogH4_exact hBridge32
theorem q11EdgeS004G024082P02LogH2_exact : hsum (q11EdgeS004G024082P02LogY ^ 2) 2 4 = q11EdgeS004G024082P02LogH2 := by
  have hBridge1 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt2 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge6 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge8 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogH2 = N3.frac (8739637797623925178971777352422903481794551246764857715209280939685507744) (43037532238966006260757794185760518628512682463925703043184738108455176295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P02LogH3 = N3.frac (1356712266574512144917552913697075890967025973553) (9340765434141362501412530380530896927129054850731) := rfl
  have hInt19 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9340765434141362501412530380530896927129054850731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8607506447793201252151558837152103725702536492785140608636947621691035259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19478168376016098516849 : Int) * (1356712266574512144917552913697075890967025973553 : Int) * (8607506447793201252151558837152103725702536492785140608636947621691035259 : Int) = (26426269966144785364043703054159951218402950795943421314466663598894497 : Int) * 921499047212123348754289 * 9340765434141362501412530380530896927129054850731 := rfl
  have hBridge23 : ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH3) = N3.frac (26426269966144785364043703054159951218402950795943421314466663598894497) (8607506447793201252151558837152103725702536492785140608636947621691035259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8607506447793201252151558837152103725702536492785140608636947621691035259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43037532238966006260757794185760518628512682463925703043184738108455176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8607506447793201252151558837152103725702536492785140608636947621691035259 + (26426269966144785364043703054159951218402950795943421314466663598894497 : Int) * 5) * (43037532238966006260757794185760518628512682463925703043184738108455176295 : Int) = (8739637797623925178971777352422903481794551246764857715209280939685507744 : Int) * 5 * 8607506447793201252151558837152103725702536492785140608636947621691035259 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH3)) = N3.frac (8739637797623925178971777352422903481794551246764857715209280939685507744) (43037532238966006260757794185760518628512682463925703043184738108455176295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43037532238966006260757794185760518628512682463925703043184738108455176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43037532238966006260757794185760518628512682463925703043184738108455176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8739637797623925178971777352422903481794551246764857715209280939685507744 : Int) * 43037532238966006260757794185760518628512682463925703043184738108455176295 = (8739637797623925178971777352422903481794551246764857715209280939685507744 : Int) * 43037532238966006260757794185760518628512682463925703043184738108455176295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH3)) = q11EdgeS004G024082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 2 3 q11EdgeS004G024082P02LogH3 q11EdgeS004G024082P02LogH2 q11EdgeS004G024082P02LogH3_exact hBridge32
theorem q11EdgeS004G024082P02LogH1_exact : hsum (q11EdgeS004G024082P02LogY ^ 2) 1 5 = q11EdgeS004G024082P02LogH1 := by
  have hBridge1 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt2 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge6 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge8 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogH1 = N3.frac (40169741362270756463039615560721201096825558003840306916204342512411471064601320708043715844315223) (118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P02LogH2 = N3.frac (8739637797623925178971777352422903481794551246764857715209280939685507744) (43037532238966006260757794185760518628512682463925703043184738108455176295) := rfl
  have hInt19 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43037532238966006260757794185760518628512682463925703043184738108455176295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39659044952568216495334483301218793102599374874200741533590748107692217450868962891714182132379255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19478168376016098516849 : Int) * (8739637797623925178971777352422903481794551246764857715209280939685507744 : Int) * (39659044952568216495334483301218793102599374874200741533590748107692217450868962891714182132379255 : Int) = (170232136567513322568377419834135998075394376546521794204531468239751204577452605443177903978656 : Int) * 921499047212123348754289 * 43037532238966006260757794185760518628512682463925703043184738108455176295 := rfl
  have hBridge23 : ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH2) = N3.frac (170232136567513322568377419834135998075394376546521794204531468239751204577452605443177903978656) (39659044952568216495334483301218793102599374874200741533590748107692217450868962891714182132379255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39659044952568216495334483301218793102599374874200741533590748107692217450868962891714182132379255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39659044952568216495334483301218793102599374874200741533590748107692217450868962891714182132379255 + (170232136567513322568377419834135998075394376546521794204531468239751204577452605443177903978656 : Int) * 3) * (118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765 : Int) = (40169741362270756463039615560721201096825558003840306916204342512411471064601320708043715844315223 : Int) * 3 * 39659044952568216495334483301218793102599374874200741533590748107692217450868962891714182132379255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH2)) = N3.frac (40169741362270756463039615560721201096825558003840306916204342512411471064601320708043715844315223) (118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40169741362270756463039615560721201096825558003840306916204342512411471064601320708043715844315223 : Int) * 118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765 = (40169741362270756463039615560721201096825558003840306916204342512411471064601320708043715844315223 : Int) * 118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH2)) = q11EdgeS004G024082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 1 4 q11EdgeS004G024082P02LogH2 q11EdgeS004G024082P02LogH1 q11EdgeS004G024082P02LogH2_exact hBridge32
theorem q11EdgeS004G024082P02LogH0_exact : hsum (q11EdgeS004G024082P02LogY ^ 2) 0 6 = q11EdgeS004G024082P02LogH0 := by
  have hBridge1 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt2 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge6 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge8 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P02LogH0 = N3.frac (36806583132426157153791431061462722020907399734519905580238074247351599281361227985592323089752969918828029211088733438804) (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P02LogH1 = N3.frac (40169741362270756463039615560721201096825558003840306916204342512411471064601320708043715844315223) (118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765) := rfl
  have hInt19 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19478168376016098516849 : Int) * (40169741362270756463039615560721201096825558003840306916204342512411471064601320708043715844315223 : Int) * (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 : Int) = (260810995291776027115372113545285808617927616912468238751761385422240450009739840373935131704385670127778708292777564109 : Int) * 921499047212123348754289 * 118977134857704649486003449903656379307798124622602224600772244323076652352606888675142546397137765 := rfl
  have hBridge23 : ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH1) = N3.frac (260810995291776027115372113545285808617927616912468238751761385422240450009739840373935131704385670127778708292777564109) (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 + (260810995291776027115372113545285808617927616912468238751761385422240450009739840373935131704385670127778708292777564109 : Int) * 1) * (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 : Int) = (36806583132426157153791431061462722020907399734519905580238074247351599281361227985592323089752969918828029211088733438804 : Int) * 1 * 36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH1)) = N3.frac (36806583132426157153791431061462722020907399734519905580238074247351599281361227985592323089752969918828029211088733438804) (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36806583132426157153791431061462722020907399734519905580238074247351599281361227985592323089752969918828029211088733438804 : Int) * 36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 = (36806583132426157153791431061462722020907399734519905580238074247351599281361227985592323089752969918828029211088733438804 : Int) * 36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P02LogY ^ 2) * q11EdgeS004G024082P02LogH1)) = q11EdgeS004G024082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 0 5 q11EdgeS004G024082P02LogH1 q11EdgeS004G024082P02LogH0 q11EdgeS004G024082P02LogH1_exact hBridge32
theorem q11EdgeS004G024082P02LogP0_exact : (q11EdgeS004G024082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P02LogP0 := by
  have hBridge1 : q11EdgeS004G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082P02LogP1_exact : (q11EdgeS004G024082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P02LogP1 := by
  have hBridge1 : q11EdgeS004G024082P02LogP1 = N3.frac (19478168376016098516849) (921499047212123348754289) := rfl
  have hBridge2 : q11EdgeS004G024082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt4 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge8 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge10 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19478168376016098516849 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 1 * 921499047212123348754289 := rfl
  have hBridge15 : (q11EdgeS004G024082P02LogP0 * (q11EdgeS004G024082P02LogY ^ 2)) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19478168376016098516849 : Int) * 921499047212123348754289 = (19478168376016098516849 : Int) * 921499047212123348754289 := rfl
  have hBridge19 : (q11EdgeS004G024082P02LogP0 * (q11EdgeS004G024082P02LogY ^ 2)) = q11EdgeS004G024082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 0 q11EdgeS004G024082P02LogP0 q11EdgeS004G024082P02LogP1 q11EdgeS004G024082P02LogP0_exact hBridge19
theorem q11EdgeS004G024082P02LogP2_exact : (q11EdgeS004G024082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P02LogP2 := by
  have hBridge1 : q11EdgeS004G024082P02LogP2 = N3.frac (379399043284433616619577649096692737536888801) (849160494012851136492048216411899720648095895521) := rfl
  have hBridge2 : q11EdgeS004G024082P02LogP1 = N3.frac (19478168376016098516849) (921499047212123348754289) := rfl
  have hBridge3 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt4 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge8 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge10 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge9.trans hBridge8
  have hInt11 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (849160494012851136492048216411899720648095895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19478168376016098516849 : Int) * (19478168376016098516849 : Int) * (849160494012851136492048216411899720648095895521 : Int) = (379399043284433616619577649096692737536888801 : Int) * 921499047212123348754289 * 921499047212123348754289 := rfl
  have hBridge15 : (q11EdgeS004G024082P02LogP1 * (q11EdgeS004G024082P02LogY ^ 2)) = N3.frac (379399043284433616619577649096692737536888801) (849160494012851136492048216411899720648095895521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (849160494012851136492048216411899720648095895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (849160494012851136492048216411899720648095895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (379399043284433616619577649096692737536888801 : Int) * 849160494012851136492048216411899720648095895521 = (379399043284433616619577649096692737536888801 : Int) * 849160494012851136492048216411899720648095895521 := rfl
  have hBridge19 : (q11EdgeS004G024082P02LogP1 * (q11EdgeS004G024082P02LogY ^ 2)) = q11EdgeS004G024082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 1 q11EdgeS004G024082P02LogP1 q11EdgeS004G024082P02LogP2 q11EdgeS004G024082P02LogP1_exact hBridge19
theorem q11EdgeS004G024082P02LogP3_exact : (q11EdgeS004G024082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P02LogP3 := by
  have hBridge1 : q11EdgeS004G024082P02LogP3 = N3.frac (7389998446793617806201574321988197723687142494732170715121937908049) (782500586163018295650141712468373065972957862980467328057904329244639569) := rfl
  have hBridge2 : q11EdgeS004G024082P02LogP2 = N3.frac (379399043284433616619577649096692737536888801) (849160494012851136492048216411899720648095895521) := rfl
  have hBridge3 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt4 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge8 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge10 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge9.trans hBridge8
  have hInt11 : (849160494012851136492048216411899720648095895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (782500586163018295650141712468373065972957862980467328057904329244639569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (379399043284433616619577649096692737536888801 : Int) * (19478168376016098516849 : Int) * (782500586163018295650141712468373065972957862980467328057904329244639569 : Int) = (7389998446793617806201574321988197723687142494732170715121937908049 : Int) * 849160494012851136492048216411899720648095895521 * 921499047212123348754289 := rfl
  have hBridge15 : (q11EdgeS004G024082P02LogP2 * (q11EdgeS004G024082P02LogY ^ 2)) = N3.frac (7389998446793617806201574321988197723687142494732170715121937908049) (782500586163018295650141712468373065972957862980467328057904329244639569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (782500586163018295650141712468373065972957862980467328057904329244639569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (782500586163018295650141712468373065972957862980467328057904329244639569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7389998446793617806201574321988197723687142494732170715121937908049 : Int) * 782500586163018295650141712468373065972957862980467328057904329244639569 = (7389998446793617806201574321988197723687142494732170715121937908049 : Int) * 782500586163018295650141712468373065972957862980467328057904329244639569 := rfl
  have hBridge19 : (q11EdgeS004G024082P02LogP2 * (q11EdgeS004G024082P02LogY ^ 2)) = q11EdgeS004G024082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 2 q11EdgeS004G024082P02LogP2 q11EdgeS004G024082P02LogP3 q11EdgeS004G024082P02LogP2_exact hBridge19
theorem q11EdgeS004G024082P02LogP4_exact : (q11EdgeS004G024082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P02LogP4 := by
  have hBridge1 : q11EdgeS004G024082P02LogP4 = N3.frac (143943634045143532965895792526242956807670937810931835122977545688395362554926258639217601) (721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441) := rfl
  have hBridge2 : q11EdgeS004G024082P02LogP3 = N3.frac (7389998446793617806201574321988197723687142494732170715121937908049) (782500586163018295650141712468373065972957862980467328057904329244639569) := rfl
  have hBridge3 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt4 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge8 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge10 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge9.trans hBridge8
  have hInt11 : (782500586163018295650141712468373065972957862980467328057904329244639569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7389998446793617806201574321988197723687142494732170715121937908049 : Int) * (19478168376016098516849 : Int) * (721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441 : Int) = (143943634045143532965895792526242956807670937810931835122977545688395362554926258639217601 : Int) * 782500586163018295650141712468373065972957862980467328057904329244639569 * 921499047212123348754289 := rfl
  have hBridge15 : (q11EdgeS004G024082P02LogP3 * (q11EdgeS004G024082P02LogY ^ 2)) = N3.frac (143943634045143532965895792526242956807670937810931835122977545688395362554926258639217601) (721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143943634045143532965895792526242956807670937810931835122977545688395362554926258639217601 : Int) * 721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441 = (143943634045143532965895792526242956807670937810931835122977545688395362554926258639217601 : Int) * 721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441 := rfl
  have hBridge19 : (q11EdgeS004G024082P02LogP3 * (q11EdgeS004G024082P02LogY ^ 2)) = q11EdgeS004G024082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 3 q11EdgeS004G024082P02LogP3 q11EdgeS004G024082P02LogP4 q11EdgeS004G024082P02LogP3_exact hBridge19
theorem q11EdgeS004G024082P02LogP5_exact : (q11EdgeS004G024082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P02LogP5 := by
  have hBridge1 : q11EdgeS004G024082P02LogP5 = N3.frac (2803758340586948999215206945688197571742271905597991007828824218709915445108732514086269013243441952361875859249) (664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449) := rfl
  have hBridge2 : q11EdgeS004G024082P02LogP4 = N3.frac (143943634045143532965895792526242956807670937810931835122977545688395362554926258639217601) (721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441) := rfl
  have hBridge3 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt4 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge8 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge10 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge9.trans hBridge8
  have hInt11 : (721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143943634045143532965895792526242956807670937810931835122977545688395362554926258639217601 : Int) * (19478168376016098516849 : Int) * (664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449 : Int) = (2803758340586948999215206945688197571742271905597991007828824218709915445108732514086269013243441952361875859249 : Int) * 721073544592149390824263332749432601865443179530922573338013601958040317288526598031166947861441 * 921499047212123348754289 := rfl
  have hBridge15 : (q11EdgeS004G024082P02LogP4 * (q11EdgeS004G024082P02LogY ^ 2)) = N3.frac (2803758340586948999215206945688197571742271905597991007828824218709915445108732514086269013243441952361875859249) (664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2803758340586948999215206945688197571742271905597991007828824218709915445108732514086269013243441952361875859249 : Int) * 664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449 = (2803758340586948999215206945688197571742271905597991007828824218709915445108732514086269013243441952361875859249 : Int) * 664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449 := rfl
  have hBridge19 : (q11EdgeS004G024082P02LogP4 * (q11EdgeS004G024082P02LogY ^ 2)) = q11EdgeS004G024082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 4 q11EdgeS004G024082P02LogP4 q11EdgeS004G024082P02LogP5 q11EdgeS004G024082P02LogP4_exact hBridge19
theorem q11EdgeS004G024082P02LogP6_exact : (q11EdgeS004G024082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P02LogP6 := by
  have hBridge1 : q11EdgeS004G024082P02LogP6 = N3.frac (54612077043612083625724956026812769195142495130521179668381580913798465358143638372154587894602188157436035024070550023489366378986401) (612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761) := rfl
  have hBridge2 : q11EdgeS004G024082P02LogP5 = N3.frac (2803758340586948999215206945688197571742271905597991007828824218709915445108732514086269013243441952361875859249) (664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449) := rfl
  have hBridge3 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hInt4 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge8 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge10 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge9.trans hBridge8
  have hInt11 : (664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2803758340586948999215206945688197571742271905597991007828824218709915445108732514086269013243441952361875859249 : Int) * (19478168376016098516849 : Int) * (612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761 : Int) = (54612077043612083625724956026812769195142495130521179668381580913798465358143638372154587894602188157436035024070550023489366378986401 : Int) * 664468584311534202303201071780317022041626765774680678936114779307806524206390693549425235600883349976368190959926470449 * 921499047212123348754289 := rfl
  have hBridge15 : (q11EdgeS004G024082P02LogP5 * (q11EdgeS004G024082P02LogY ^ 2)) = N3.frac (54612077043612083625724956026812769195142495130521179668381580913798465358143638372154587894602188157436035024070550023489366378986401) (612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54612077043612083625724956026812769195142495130521179668381580913798465358143638372154587894602188157436035024070550023489366378986401 : Int) * 612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761 = (54612077043612083625724956026812769195142495130521179668381580913798465358143638372154587894602188157436035024070550023489366378986401 : Int) * 612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761 := rfl
  have hBridge19 : (q11EdgeS004G024082P02LogP5 * (q11EdgeS004G024082P02LogY ^ 2)) = q11EdgeS004G024082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02LogY ^ 2) 5 q11EdgeS004G024082P02LogP5 q11EdgeS004G024082P02LogP6 q11EdgeS004G024082P02LogP5_exact hBridge19
def q11EdgeS004G024082P02LogPositive : QI := ⟨((1202254981921 : Rat) / 1099511627776), ((601127490991 : Rat) / 549755813888)⟩
theorem q11EdgeS004G024082P02LogPositive_exact : logPos q11EdgeS004G024082P02LogArgument q11EdgeS004G024082P02LogK = q11EdgeS004G024082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082P02LogArgument q11EdgeS004G024082P02LogK q11EdgeS004G024082P02LogDown q11EdgeS004G024082P02LogUp q11EdgeS004G024082P02LogY q11EdgeS004G024082P02LogH0 q11EdgeS004G024082P02LogP6 q11EdgeS004G024082P02LogPositive
    q11EdgeS004G024082P02LogDown_exact q11EdgeS004G024082P02LogUp_exact q11EdgeS004G024082P02LogY_exact q11EdgeS004G024082P02LogH0_exact q11EdgeS004G024082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P02LogDown = N3.frac (410191605095) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082P02LogUp = N3.frac (820383210191) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082P02LogY = N3.frac (-139564208793) (959947418983) := rfl
  have hBridge7 : q11EdgeS004G024082P02LogH0 = N3.frac (36806583132426157153791431061462722020907399734519905580238074247351599281361227985592323089752969918828029211088733438804) (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695) := rfl
  have hBridge8 : q11EdgeS004G024082P02LogP6 = N3.frac (54612077043612083625724956026812769195142495130521179668381580913798465358143638372154587894602188157436035024070550023489366378986401) (612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (410191605095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410191605094 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959947418983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959947418982 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-139564208793 : Int) * 1 < (0 : Int) * 959947418983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139564208792 rfl
  have hBridge16 : q11EdgeS004G024082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082P02LogY) = N3.frac (139564208793) (959947418983) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-139564208793) (959947418983))
  have hInt18 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-139564208793 : Int) * (36806583132426157153791431061462722020907399734519905580238074247351599281361227985592323089752969918828029211088733438804 : Int) * (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 : Int) = (-5136881653250836165666377896236248952112039247867248872014992408905614929386367175836081775476198372543163330677091064503162344203572 : Int) * 959947418983 * 36545772137134381126676058947917436212289472117607437341486312861929358831351488145218387958048584248700250502795955874695 := rfl
  have hBridge22 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0) = N3.frac (-5136881653250836165666377896236248952112039247867248872014992408905614929386367175836081775476198372543163330677091064503162344203572) (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5136881653250836165666377896236248952112039247867248872014992408905614929386367175836081775476198372543163330677091064503162344203572 : Int) * (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 : Int) = (-10273763306501672331332755792472497904224078495734497744029984817811229858772734351672163550952396745086326661354182129006324688407144 : Int) * 1 * 35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) = N3.frac (-10273763306501672331332755792472497904224078495734497744029984817811229858772734351672163550952396745086326661354182129006324688407144) (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587782684918073117128673666510656331247016268238209637893768680627438950852902239364649598517884831190290257804724485740773749562871996009886697994332261063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139564208793 : Int) * (54612077043612083625724956026812769195142495130521179668381580913798465358143638372154587894602188157436035024070550023489366378986401 : Int) * (587782684918073117128673666510656331247016268238209637893768680627438950852902239364649598517884831190290257804724485740773749562871996009886697994332261063 : Int) = (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993 : Int) * 959947418983 * 612307167345467219776489246695767873553545459440023673530236433791018891449667578635673114252824793659441339981283900426274885239436920720505761 := rfl
  have hBridge32 : ((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) = N3.frac (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993) (587782684918073117128673666510656331247016268238209637893768680627438950852902239364649598517884831190290257804724485740773749562871996009886697994332261063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959947418983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-139564208793 : Int) * (-139564208793 : Int) * (921499047212123348754289 : Int) = (19478168376016098516849 : Int) * 959947418983 * 959947418983 := rfl
  have hBridge37 : (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) = N3.frac (19478168376016098516849) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082P02LogY ^ 2) = (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogY) := pow_two q11EdgeS004G024082P02LogY
  have hBridge39 : (q11EdgeS004G024082P02LogY ^ 2) = N3.frac (19478168376016098516849) (921499047212123348754289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 921499047212123348754289 - (19478168376016098516849 : Int) * 1) * (921499047212123348754289 : Int) = (902020878836107250237440 : Int) * 1 * 921499047212123348754289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2)) = N3.frac (902020878836107250237440) (921499047212123348754289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (587782684918073117128673666510656331247016268238209637893768680627438950852902239364649598517884831190290257804724485740773749562871996009886697994332261063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (921499047212123348754289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (575358439727610566520281236987099699248050606358124025942670828199280913540576784952680109405620856765773576449436771227964056418536077934772817540656660480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (902020878836107250237440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993 : Int) * 921499047212123348754289 * (575358439727610566520281236987099699248050606358124025942670828199280913540576784952680109405620856765773576449436771227964056418536077934772817540656660480 : Int) = (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993 : Int) * 587782684918073117128673666510656331247016268238209637893768680627438950852902239364649598517884831190290257804724485740773749562871996009886697994332261063 * (902020878836107250237440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))) = N3.frac (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993) (575358439727610566520281236987099699248050606358124025942670828199280913540576784952680109405620856765773576449436771227964056418536077934772817540656660480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (575358439727610566520281236987099699248050606358124025942670828199280913540576784952680109405620856765773576449436771227964056418536077934772817540656660480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993 : Int) * (287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240 : Int) = (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993 : Int) * 1 * 575358439727610566520281236987099699248050606358124025942670828199280913540576784952680109405620856765773576449436771227964056418536077934772817540656660480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2)))) = N3.frac (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993) (287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G024082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G024082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((820383210191 : Int) * 549755813888 - (410191605095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G024082P02LogUp - q11EdgeS004G024082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (820383210190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (410191605095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (820383210190 : Int) = (1 : Int) * 1099511627776 * (410191605095 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082P02LogUp - q11EdgeS004G024082P02LogDown) / q11EdgeS004G024082P02LogDown) = N3.frac (1) (820383210190) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10273763306501672331332755792472497904224078495734497744029984817811229858772734351672163550952396745086326661354182129006324688407144 : Int) * 287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240 - (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993 : Int) * 35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185) * (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) = (-926714900752319761811125071359733467451961616504921089988675380828420334386974305676990643536598991044665670507542293579857689401111713310543235226527091059 : Int) * 35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 * 287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) = N3.frac (-926714900752319761811125071359733467451961616504921089988675380828420334386974305676990643536598991044665670507542293579857689401111713310543235226527091059) (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-926714900752319761811125071359733467451961616504921089988675380828420334386974305676990643536598991044665670507542293579857689401111713310543235226527091059 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640) * (301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 : Int) = (329987905754267468345309780660728248152125193595446659520324848666341039022439236620309843224592702993925339076901557674270945573069270427916785290626956212584169047183101 : Int) * 3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) + ((q11EdgeS004G024082P02LogK : Rat) * L2.lo)) = N3.frac (329987905754267468345309780660728248152125193595446659520324848666341039022439236620309843224592702993925339076901557674270945573069270427916785290626956212584169047183101) (301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10273763306501672331332755792472497904224078495734497744029984817811229858772734351672163550952396745086326661354182129006324688407144 : Int) * 287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240 + (7621891323134079006038454228916841026269385751783043706146673459048792753966936268656069542195130065679074747641443024240620983732132436871623993 : Int) * 35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185) * (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) = (-926714900584638152702175333226887474415791113926994603449448419293193518287900865089718045626165461116372809062602649131745942867818051668436321615351363213 : Int) * 35082019637782985092383710356991705314969818424560802905164681220830324051827918226678513413200706130857033642584525867003821412335185 * 287679219863805283260140618493549849624025303179062012971335414099640456770288392476340054702810428382886788224718385613982028209268038967386408770328330240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) = N3.frac (-926714900584638152702175333226887474415791113926994603449448419293193518287900865089718045626165461116372809062602649131745942867818051668436321615351363213) (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820383210190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-926714900584638152702175333226887474415791113926994603449448419293193518287900865089718045626165461116372809062602649131745942867818051668436321615351363213 : Int) * 820383210190 + (1 : Int) * 3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640) * (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) = (-926714900580780843850414496441811158904330867929655345865818418867179205447254936238065357810399789953093593254189525139516252205048196731527415360884553357 : Int) * 3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 * 820383210190 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) + ((q11EdgeS004G024082P02LogUp - q11EdgeS004G024082P02LogDown) / q11EdgeS004G024082P02LogDown)) = N3.frac (-926714900580780843850414496441811158904330867929655345865818418867179205447254936238065357810399789953093593254189525139516252205048196731527415360884553357) (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-926714900580780843850414496441811158904330867929655345865818418867179205447254936238065357810399789953093593254189525139516252205048196731527415360884553357 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640) * (301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 : Int) = (329987905770626694378238201467129121792123995988608799490587902429843207031728858788766624209008286196864521211226069952328515700271048941112149716881842320914180509675779 : Int) * 3164471418501858115861546803429048345864278334969682142684689555096045024473172317239740601730914712211754670471902241753802310301948428641250496473611632640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) + ((q11EdgeS004G024082P02LogUp - q11EdgeS004G024082P02LogDown) / q11EdgeS004G024082P02LogDown)) + ((q11EdgeS004G024082P02LogK : Rat) * L2.hi)) = N3.frac (329987905770626694378238201467129121792123995988608799490587902429843207031728858788766624209008286196864521211226069952328515700271048941112149716881842320914180509675779) (301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1202254981921 : Int) * 301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 ≤ (329987905754267468345309780660728248152125193595446659520324848666341039022439236620309843224592702993925339076901557674270945573069270427916785290626956212584169047183101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214768741125152946696571145716026184444020556555192418700919538345764414888903529750885585180542477219237997566075904291512938402290400076686694617351604476646328029413376 rfl
  have hInt115 : (329987905754267468345309780660728248152125193595446659520324848666341039022439236620309843224592702993925339076901557674270945573069270427916785290626956212584169047183101 : Int) * 1099511627776 < ((1202254981921 : Int)+1) * 301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87018770557534633017397780087067568022589239489126938473447370213657603588838886367711502844637835148368610869736305958750496036600860894501897957112395523353671970586623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) + ((q11EdgeS004G024082P02LogK : Rat) * L2.lo))) = N3.frac (1202254981921) 1099511627776 := root129_rdn_cert (1202254981921 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1202254981982 : Int)-1) * 301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 < (329987905770626694378238201467129121792123995988608799490587902429843207031728858788766624209008286196864521211226069952328515700271048941112149716881842320914180509675779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94677284784541100797366733433974478443701644495513466659776711179509266088288704714961879193747631204123868481720147274605741114470977214405276592932380594709086290837503 rfl
  have hInt119 : (329987905770626694378238201467129121792123995988608799490587902429843207031728858788766624209008286196864521211226069952328515700271048941112149716881842320914180509675779 : Int) * 1099511627776 ≤ (1202254981982 : Int) * 301787511682687579713968925803093752466609796044319357174366908559422018477742416118597088025180312367606608435812210250263434438891260971188592574464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207110226898146478916602192369119274022908151548805890514590197379912752389453711403635208831432681163482739954092062975657693324420283756783315981531619405290913709162496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) + ((q11EdgeS004G024082P02LogUp - q11EdgeS004G024082P02LogDown) / q11EdgeS004G024082P02LogDown)) + ((q11EdgeS004G024082P02LogK : Rat) * L2.hi))) = N3.frac (1202254981982) 1099511627776 := root129_rup_cert (1202254981982 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082P02LogPositive.lo = N3.frac (1202254981921) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082P02LogPositive.hi = N3.frac (601127490991) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1202254981921 : Int) * 1099511627776 = (1202254981921 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) + ((q11EdgeS004G024082P02LogK : Rat) * L2.lo))) = q11EdgeS004G024082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1202254981982 : Int) * 549755813888 = (601127490991 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082P02LogY * q11EdgeS004G024082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P02LogY) * q11EdgeS004G024082P02LogP6) / ((1 : Rat) - (q11EdgeS004G024082P02LogY ^ 2))))) + ((q11EdgeS004G024082P02LogUp - q11EdgeS004G024082P02LogDown) / q11EdgeS004G024082P02LogDown)) + ((q11EdgeS004G024082P02LogK : Rat) * L2.hi))) = q11EdgeS004G024082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082P02LogValue : QI := ⟨((1202254981921 : Rat) / 1099511627776), ((601127490991 : Rat) / 549755813888)⟩
theorem q11EdgeS004G024082P02LogValue_exact : logI q11EdgeS004G024082P02LogArgument = q11EdgeS004G024082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082P02LogArgument q11EdgeS004G024082P02LogK q11EdgeS004G024082P02LogPositive q11EdgeS004G024082P02LogValue q11EdgeS004G024082P02LogK_exact q11EdgeS004G024082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P02LogArgument = N3.frac (103468728536622518344708023147682574743936601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (103468728536622518344708023147682574743936601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103468728536622518344708023147682574743936600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P02LogPositive.lo = N3.frac (1202254981921) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082P02LogPositive.hi = N3.frac (601127490991) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G024082P02LogValue.lo = N3.frac (1202254981921) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082P02LogValue.hi = N3.frac (601127490991) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1202254981921 : Int) * 1099511627776 = (1202254981921 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082P02LogPositive.lo = q11EdgeS004G024082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (601127490991 : Int) * 549755813888 = (601127490991 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G024082P02LogPositive.hi = q11EdgeS004G024082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082P02AtanMagnitude : Rat := ((8954637468094803382949 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082P02AtanReduced : Rat := ((4825266453950000000000 : Rat) / 8954637468094803382949)
def q11EdgeS004G024082P02AtanRatio : Rat := ((695895439805196617051 : Rat) / 22734541390139606765898)
def q11EdgeS004G024082P02AtanDown : Rat := ((16827810921 : Rat) / 549755813888)
def q11EdgeS004G024082P02AtanUp : Rat := ((33655621843 : Rat) / 1099511627776)
def q11EdgeS004G024082P02AtanIndex : Nat := 2
theorem q11EdgeS004G024082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082P02AtanArgument = q11EdgeS004G024082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082P02AtanArgument = N3.frac (8954637468094803382949) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (8954637468094803382949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8954637468094803382949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082P02AtanMagnitude = N3.frac (8954637468094803382949) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8954637468094803382949 : Int) * 4825266453950000000000 = (8954637468094803382949 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082P02AtanArgument = q11EdgeS004G024082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082P02AtanMagnitude = q11EdgeS004G024082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G024082P02AtanMagnitude = N3.frac (8954637468094803382949) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (1 : Int) * 4825266453950000000000 < (8954637468094803382949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4129371014144803382948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4825266453950000000000 * (8954637468094803382949 : Int) = (4825266453950000000000 : Int) * 1 * (8954637468094803382949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082P02AtanMagnitude) = N3.frac (4825266453950000000000) (8954637468094803382949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082P02AtanReduced = N3.frac (4825266453950000000000) (8954637468094803382949) := rfl
  have hInt14 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4825266453950000000000 : Int) * 8954637468094803382949 = (4825266453950000000000 : Int) * 8954637468094803382949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082P02AtanMagnitude) = q11EdgeS004G024082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082P02AtanIndex_exact : atIdx q11EdgeS004G024082P02AtanReduced = q11EdgeS004G024082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G024082P02AtanReduced = N3.frac (4825266453950000000000) (8954637468094803382949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8954637468094803382949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8954637468094803382948 rfl
  have hInt12 : (1 : Int) * 8954637468094803382949 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29647494163505196617051 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8954637468094803382949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8954637468094803382948 rfl
  have hInt24 : (3 : Int) * 8954637468094803382949 ≤ (4825266453950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11738219227315589851153 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8954637468094803382949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8954637468094803382948 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4825266453950000000000 : Int) * 8 < (5 : Int) * 8954637468094803382949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6171055708874016914744 rfl
  have hBridge37 : q11EdgeS004G024082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G024082P02AtanIndex]
theorem q11EdgeS004G024082P02AtanRatio_exact : (q11EdgeS004G024082P02AtanReduced - (q11EdgeS004G024082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082P02AtanReduced * ((q11EdgeS004G024082P02AtanIndex : Rat) / 4)) = q11EdgeS004G024082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G024082P02AtanReduced = N3.frac (4825266453950000000000) (8954637468094803382949) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G024082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17909274936189606765898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4825266453950000000000 : Int) * 2 - (1 : Int) * 8954637468094803382949) * (17909274936189606765898 : Int) = (695895439805196617051 : Int) * 8954637468094803382949 * 2 := rfl
  have hBridge16 : (q11EdgeS004G024082P02AtanReduced - ((q11EdgeS004G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (695895439805196617051) (17909274936189606765898) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4825266453950000000000 : Int) * (1 : Int) * (8954637468094803382949 : Int) = (2412633226975000000000 : Int) * 8954637468094803382949 * 2 := rfl
  have hBridge22 : (q11EdgeS004G024082P02AtanReduced * ((q11EdgeS004G024082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2412633226975000000000) (8954637468094803382949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8954637468094803382949 + (2412633226975000000000 : Int) * 1) * (8954637468094803382949 : Int) = (11367270695069803382949 : Int) * 1 * 8954637468094803382949 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082P02AtanReduced * ((q11EdgeS004G024082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11367270695069803382949) (8954637468094803382949) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17909274936189606765898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8954637468094803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22734541390139606765898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11367270695069803382949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (695895439805196617051 : Int) * 8954637468094803382949 * (22734541390139606765898 : Int) = (695895439805196617051 : Int) * 17909274936189606765898 * (11367270695069803382949 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P02AtanReduced - ((q11EdgeS004G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P02AtanReduced * ((q11EdgeS004G024082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (695895439805196617051) (22734541390139606765898) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082P02AtanRatio = N3.frac (695895439805196617051) (22734541390139606765898) := rfl
  have hInt35 : (22734541390139606765898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22734541390139606765898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (695895439805196617051 : Int) * 22734541390139606765898 = (695895439805196617051 : Int) * 22734541390139606765898 := rfl
  have hBridge38 : ((q11EdgeS004G024082P02AtanReduced - ((q11EdgeS004G024082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P02AtanReduced * ((q11EdgeS004G024082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082P02AtanDown_exact : rdn q11EdgeS004G024082P02AtanRatio = q11EdgeS004G024082P02AtanDown := by
  have hBridge1 : q11EdgeS004G024082P02AtanRatio = N3.frac (695895439805196617051) (22734541390139606765898) := rfl
  have hInt2 : 0 < (22734541390139606765898 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33655621842 : Int) * 22734541390139606765898 ≤ (695895439805196617051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4271563857825817264460 rfl
  have hInt4 : (695895439805196617051 : Int) * 1099511627776 < ((33655621842 : Int)+1) * 22734541390139606765898 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18462977532313789501437 rfl
  have hBridge5 : (rdn q11EdgeS004G024082P02AtanRatio) = N3.frac (33655621842) 1099511627776 := root129_rdn_cert (33655621842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33655621842 : Int) * 549755813888 = (16827810921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082P02AtanRatio) = q11EdgeS004G024082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082P02AtanUp_exact : rup q11EdgeS004G024082P02AtanRatio = q11EdgeS004G024082P02AtanUp := by
  have hBridge1 : q11EdgeS004G024082P02AtanRatio = N3.frac (695895439805196617051) (22734541390139606765898) := rfl
  have hInt2 : 0 < (22734541390139606765898 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33655621843 : Int)-1) * 22734541390139606765898 < (695895439805196617051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4271563857825817264459 rfl
  have hInt4 : (695895439805196617051 : Int) * 1099511627776 ≤ (33655621843 : Int) * 22734541390139606765898 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18462977532313789501438 rfl
  have hBridge5 : (rup q11EdgeS004G024082P02AtanRatio) = N3.frac (33655621843) 1099511627776 := root129_rup_cert (33655621843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P02AtanUp = N3.frac (33655621843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33655621843 : Int) * 1099511627776 = (33655621843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082P02AtanRatio) = q11EdgeS004G024082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082P02AtanH0 : Rat := ((970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G024082P02AtanH1 : Rat := ((3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G024082P02AtanH2 : Rat := ((2124316263399828279832161608966810118082355107457654170677732150853883213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G024082P02AtanH3 : Rat := ((1004050714390033269112406085132051362707948171751 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G024082P02AtanH4 : Rat := ((3321997426956693888627815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G024082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P02AtanP1 : Rat := ((283175220392926868241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G024082P02AtanP2 : Rat := ((80188205444582704870503899825680174434081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G024082P02AtanP3 : Rat := ((22707312749683005695105800647874819859090959440886041826921521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G024082P02AtanP4 : Rat := ((6430148292422603352874711815015784195780773219118625495531008417132427408614314561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G024082P02AtanP5 : Rat := ((1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G024082P02AtanP6 : Rat := ((515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G024082P02AtanH6_exact : hsum (-q11EdgeS004G024082P02AtanDown ^ 2) 6 0 = q11EdgeS004G024082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge8 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (-283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082P02AtanH5_exact : hsum (-q11EdgeS004G024082P02AtanDown ^ 2) 5 1 = q11EdgeS004G024082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge8 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (-283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-283175220392926868241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH6)) = q11EdgeS004G024082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P02AtanDown ^ 2) 5 0 q11EdgeS004G024082P02AtanH6 q11EdgeS004G024082P02AtanH5 q11EdgeS004G024082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_556b7ff9be8c5b7e : q11EdgeS004G024082P02AtanH4 = N3.frac (3321997426956693888627815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanH4_exact : hsum (-q11EdgeS004G024082P02AtanDown ^ 2) 4 2 = q11EdgeS004G024082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge8 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (-283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P02AtanH4 = N3.frac (3321997426956693888627815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_556b7ff9be8c5b7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-283175220392926868241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-283175220392926868241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH5) = N3.frac (-283175220392926868241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-283175220392926868241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321997426956693888627815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH5)) = N3.frac (3321997426956693888627815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321997426956693888627815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321997426956693888627815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH5)) = q11EdgeS004G024082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P02AtanDown ^ 2) 4 1 q11EdgeS004G024082P02AtanH5 q11EdgeS004G024082P02AtanH4 q11EdgeS004G024082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_45913b5f01000c8c : q11EdgeS004G024082P02AtanH3 = N3.frac (1004050714390033269112406085132051362707948171751) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanH3_exact : hsum (-q11EdgeS004G024082P02AtanDown ^ 2) 3 3 = q11EdgeS004G024082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge8 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (-283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P02AtanH3 = N3.frac (1004050714390033269112406085132051362707948171751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_45913b5f01000c8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P02AtanH4 = N3.frac (3321997426956693888627815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_556b7ff9be8c5b7e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-283175220392926868241 : Int) * (3321997426956693888627815 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-104523039280355307518176765770459043643635935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH4) = N3.frac (-104523039280355307518176765770459043643635935) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-104523039280355307518176765770459043643635935 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004050714390033269112406085132051362707948171751 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH4)) = N3.frac (1004050714390033269112406085132051362707948171751) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004050714390033269112406085132051362707948171751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004050714390033269112406085132051362707948171751 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH4)) = q11EdgeS004G024082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P02AtanDown ^ 2) 3 2 q11EdgeS004G024082P02AtanH4 q11EdgeS004G024082P02AtanH3 q11EdgeS004G024082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a8fbc18d43c8c049 : q11EdgeS004G024082P02AtanH2 = N3.frac (2124316263399828279832161608966810118082355107457654170677732150853883213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanH2_exact : hsum (-q11EdgeS004G024082P02AtanDown ^ 2) 2 4 = q11EdgeS004G024082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge8 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (-283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P02AtanH2 = N3.frac (2124316263399828279832161608966810118082355107457654170677732150853883213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a8fbc18d43c8c049
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P02AtanH3 = N3.frac (1004050714390033269112406085132051362707948171751) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_45913b5f01000c8c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-283175220392926868241 : Int) * (1004050714390033269112406085132051362707948171751 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-284322282333073339548639322902744254517291194164977662465062015259991 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH3) = N3.frac (-284322282333073339548639322902744254517291194164977662465062015259991) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-284322282333073339548639322902744254517291194164977662465062015259991 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124316263399828279832161608966810118082355107457654170677732150853883213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH3)) = N3.frac (2124316263399828279832161608966810118082355107457654170677732150853883213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124316263399828279832161608966810118082355107457654170677732150853883213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124316263399828279832161608966810118082355107457654170677732150853883213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH3)) = q11EdgeS004G024082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P02AtanDown ^ 2) 2 3 q11EdgeS004G024082P02AtanH3 q11EdgeS004G024082P02AtanH2 q11EdgeS004G024082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b6ecafa88368faf6 : q11EdgeS004G024082P02AtanH1 = N3.frac (3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanH1_exact : hsum (-q11EdgeS004G024082P02AtanDown ^ 2) 1 5 = q11EdgeS004G024082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge8 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (-283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P02AtanH1 = N3.frac (3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b6ecafa88368faf6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P02AtanH2 = N3.frac (2124316263399828279832161608966810118082355107457654170677732150853883213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a8fbc18d43c8c049
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-283175220392926868241 : Int) * (2124316263399828279832161608966810118082355107457654170677732150853883213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-601553726072525257634811703906367870006917249082256057360571427727954953206835164877652738333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH2) = N3.frac (-601553726072525257634811703906367870006917249082256057360571427727954953206835164877652738333) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-601553726072525257634811703906367870006917249082256057360571427727954953206835164877652738333 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH2)) = N3.frac (3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH2)) = q11EdgeS004G024082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P02AtanDown ^ 2) 1 4 q11EdgeS004G024082P02AtanH2 q11EdgeS004G024082P02AtanH1 q11EdgeS004G024082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_970b2a3fd541e8d0 : q11EdgeS004G024082P02AtanH0 = N3.frac (970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanH0_exact : hsum (-q11EdgeS004G024082P02AtanDown ^ 2) 0 6 = q11EdgeS004G024082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge8 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (-283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P02AtanH0 = N3.frac (970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_970b2a3fd541e8d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P02AtanH1 = N3.frac (3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b6ecafa88368faf6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-283175220392926868241 : Int) * (3210519592062213602828983677682333881241702846328188061631086328730701269615170946688337367841961 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-303046531019342333134489516365895320436899697963879854109142350371365232738806672901229965638989267877271653452686867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH1) = N3.frac (-303046531019342333134489516365895320436899697963879854109142350371365232738806672901229965638989267877271653452686867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-303046531019342333134489516365895320436899697963879854109142350371365232738806672901229965638989267877271653452686867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH1)) = N3.frac (970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P02AtanDown ^ 2)) * q11EdgeS004G024082P02AtanH1)) = q11EdgeS004G024082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P02AtanDown ^ 2) 0 5 q11EdgeS004G024082P02AtanH1 q11EdgeS004G024082P02AtanH0 q11EdgeS004G024082P02AtanH1_exact hBridge33
theorem q11EdgeS004G024082P02AtanP0_exact : (q11EdgeS004G024082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d8d5ed26db19d9f3 : q11EdgeS004G024082P02AtanP1 = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanP1_exact : (q11EdgeS004G024082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G024082P02AtanP1 = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8d5ed26db19d9f3
  have hBridge2 : q11EdgeS004G024082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge10 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (283175220392926868241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P02AtanP0 * (q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283175220392926868241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (283175220392926868241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P02AtanP0 * (q11EdgeS004G024082P02AtanDown ^ 2)) = q11EdgeS004G024082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02AtanDown ^ 2) 0 q11EdgeS004G024082P02AtanP0 q11EdgeS004G024082P02AtanP1 q11EdgeS004G024082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a2321168e3eb732a : q11EdgeS004G024082P02AtanP2 = N3.frac (80188205444582704870503899825680174434081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanP2_exact : (q11EdgeS004G024082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G024082P02AtanP2 = N3.frac (80188205444582704870503899825680174434081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2321168e3eb732a
  have hBridge2 : q11EdgeS004G024082P02AtanP1 = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d8d5ed26db19d9f3
  have hBridge3 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge10 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283175220392926868241 : Int) * (283175220392926868241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (80188205444582704870503899825680174434081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P02AtanP1 * (q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (80188205444582704870503899825680174434081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80188205444582704870503899825680174434081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (80188205444582704870503899825680174434081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P02AtanP1 * (q11EdgeS004G024082P02AtanDown ^ 2)) = q11EdgeS004G024082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02AtanDown ^ 2) 1 q11EdgeS004G024082P02AtanP1 q11EdgeS004G024082P02AtanP2 q11EdgeS004G024082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f7dce95bab66412 : q11EdgeS004G024082P02AtanP3 = N3.frac (22707312749683005695105800647874819859090959440886041826921521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanP3_exact : (q11EdgeS004G024082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G024082P02AtanP3 = N3.frac (22707312749683005695105800647874819859090959440886041826921521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f7dce95bab66412
  have hBridge2 : q11EdgeS004G024082P02AtanP2 = N3.frac (80188205444582704870503899825680174434081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a2321168e3eb732a
  have hBridge3 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge10 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80188205444582704870503899825680174434081 : Int) * (283175220392926868241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (22707312749683005695105800647874819859090959440886041826921521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P02AtanP2 * (q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (22707312749683005695105800647874819859090959440886041826921521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22707312749683005695105800647874819859090959440886041826921521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (22707312749683005695105800647874819859090959440886041826921521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P02AtanP2 * (q11EdgeS004G024082P02AtanDown ^ 2)) = q11EdgeS004G024082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02AtanDown ^ 2) 2 q11EdgeS004G024082P02AtanP2 q11EdgeS004G024082P02AtanP3 q11EdgeS004G024082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b5f2b89e1cd8180c : q11EdgeS004G024082P02AtanP4 = N3.frac (6430148292422603352874711815015784195780773219118625495531008417132427408614314561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanP4_exact : (q11EdgeS004G024082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G024082P02AtanP4 = N3.frac (6430148292422603352874711815015784195780773219118625495531008417132427408614314561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b5f2b89e1cd8180c
  have hBridge2 : q11EdgeS004G024082P02AtanP3 = N3.frac (22707312749683005695105800647874819859090959440886041826921521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4f7dce95bab66412
  have hBridge3 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge10 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22707312749683005695105800647874819859090959440886041826921521 : Int) * (283175220392926868241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6430148292422603352874711815015784195780773219118625495531008417132427408614314561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P02AtanP3 * (q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (6430148292422603352874711815015784195780773219118625495531008417132427408614314561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6430148292422603352874711815015784195780773219118625495531008417132427408614314561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6430148292422603352874711815015784195780773219118625495531008417132427408614314561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P02AtanP3 * (q11EdgeS004G024082P02AtanDown ^ 2)) = q11EdgeS004G024082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02AtanDown ^ 2) 3 q11EdgeS004G024082P02AtanP3 q11EdgeS004G024082P02AtanP4 q11EdgeS004G024082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_50cbe88ba4129031 : q11EdgeS004G024082P02AtanP5 = N3.frac (1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanP5_exact : (q11EdgeS004G024082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G024082P02AtanP5 = N3.frac (1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_50cbe88ba4129031
  have hBridge2 : q11EdgeS004G024082P02AtanP4 = N3.frac (6430148292422603352874711815015784195780773219118625495531008417132427408614314561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b5f2b89e1cd8180c
  have hBridge3 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge10 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6430148292422603352874711815015784195780773219118625495531008417132427408614314561 : Int) * (283175220392926868241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P02AtanP4 * (q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P02AtanP4 * (q11EdgeS004G024082P02AtanDown ^ 2)) = q11EdgeS004G024082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02AtanDown ^ 2) 4 q11EdgeS004G024082P02AtanP4 q11EdgeS004G024082P02AtanP5 q11EdgeS004G024082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7bbaaf72f75678c2 : q11EdgeS004G024082P02AtanP6 = N3.frac (515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanP6_exact : (q11EdgeS004G024082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G024082P02AtanP6 = N3.frac (515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7bbaaf72f75678c2
  have hBridge2 : q11EdgeS004G024082P02AtanP5 = N3.frac (1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_50cbe88ba4129031
  have hBridge3 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16827810921 : Int) * (16827810921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (283175220392926868241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P02AtanDown ^ 2) = (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanDown) := pow_two q11EdgeS004G024082P02AtanDown
  have hBridge10 : (q11EdgeS004G024082P02AtanDown ^ 2) = N3.frac (283175220392926868241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1820858659865973068289861556978900711032296530124867007584327907574862779216843692393472265896574757201 : Int) * (283175220392926868241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P02AtanP5 * (q11EdgeS004G024082P02AtanDown ^ 2)) = N3.frac (515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P02AtanP5 * (q11EdgeS004G024082P02AtanDown ^ 2)) = q11EdgeS004G024082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P02AtanDown ^ 2) 5 q11EdgeS004G024082P02AtanP5 q11EdgeS004G024082P02AtanP6 q11EdgeS004G024082P02AtanP5_exact hBridge19
def q11EdgeS004G024082P02AtanSeries : QI := ⟨((64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391 : Rat) / (5005 * 2 ^ 507)), ((64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G024082P02AtanShifted : QI := ⟨((98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871 : Rat) / (477313995361328125 * 2 ^ 507)), ((19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G024082P02AtanPositive : QI := ⟨((43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067 : Rat) / (95462799072265625 * 2 ^ 507)), ((215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G024082P02AtanValue : QI := ⟨((1183677772335 : Rat) / 1099511627776), ((1183677772337 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9f77537176e431e2 : q11EdgeS004G024082P02AtanSeries.lo = N3.frac (64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b9f30cd192ec9a9 : q11EdgeS004G024082P02AtanSeries.hi = N3.frac (64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanSeries_exact : atser q11EdgeS004G024082P02AtanRatio = q11EdgeS004G024082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082P02AtanRatio q11EdgeS004G024082P02AtanDown q11EdgeS004G024082P02AtanUp q11EdgeS004G024082P02AtanH0 q11EdgeS004G024082P02AtanP6 q11EdgeS004G024082P02AtanSeries
    q11EdgeS004G024082P02AtanDown_exact q11EdgeS004G024082P02AtanUp_exact q11EdgeS004G024082P02AtanH0_exact q11EdgeS004G024082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P02AtanDown = N3.frac (16827810921) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082P02AtanUp = N3.frac (33655621843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082P02AtanH0 = N3.frac (970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_970b2a3fd541e8d0
  have hBridge7 : q11EdgeS004G024082P02AtanP6 = N3.frac (515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7bbaaf72f75678c2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16827810921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16827810921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G024082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16827810921 : Int) * (970562386148140625457421058551172748836727875926304726044136807130243219216952462792346290554725332121598042027707259373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (16332440321135499940916160709582805220232279396417803660099438491044377513725229721714891063410646092031179631606069203867949012533 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanH0) = N3.frac (16332440321135499940916160709582805220232279396417803660099438491044377513725229721714891063410646092031179631606069203867949012533) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16827810921 : Int) * (515622052311916384857697604690227671399906630724154236131448829746386593410748473392125650148142865067270906575923892953441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8676790403002899839547202783121754030759748158880236793261207408758913976885379799332089930967143772647250761343902801506749404329161 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanP6) = N3.frac (8676790403002899839547202783121754030759748158880236793261207408758913976885379799332089930967143772647250761343902801506749404329161) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8676790403002899839547202783121754030759748158880236793261207408758913976885379799332089930967143772647250761343902801506749404329161 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8676790403002899839547202783121754030759748158880236793261207408758913976885379799332089930967143772647250761343902801506749404329161 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanP6) / (13 : Rat)) = N3.frac (8676790403002899839547202783121754030759748158880236793261207408758913976885379799332089930967143772647250761343902801506749404329161) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16332440321135499940916160709582805220232279396417803660099438491044377513725229721714891063410646092031179631606069203867949012533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8676790403002899839547202783121754030759748158880236793261207408758913976885379799332089930967143772647250761343902801506749404329161 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanH0) - ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanP6) / (13 : Rat))) = N3.frac (64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16332440321135499940916160709582805220232279396417803660099438491044377513725229721714891063410646092031179631606069203867949012533 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8676790403002899839547202783121754030759748158880236793261207408758913976885379799332089930967143772647250761343902801506749404329161 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (64170303604991192675923257645388889039072988752728290265205755675677182035601878349290775673260212908897526366193895305047677759544210576006108669420364361 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanH0) + ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanP6) / (13 : Rat))) = N3.frac (64170303604991192675923257645388889039072988752728290265205755675677182035601878349290775673260212908897526366193895305047677759544210576006108669420364361) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33655621843 : Int) * 549755813888 - (16827810921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G024082P02AtanUp - q11EdgeS004G024082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((64170303604991192675923257645388889039072988752728290265205755675677182035601878349290775673260212908897526366193895305047677759544210576006108669420364361 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanH0) + ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P02AtanUp - q11EdgeS004G024082P02AtanDown)) = N3.frac (64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G024082P02AtanSeries.lo = N3.frac (64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f77537176e431e2
  have hBridge52 : q11EdgeS004G024082P02AtanSeries.hi = N3.frac (64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b9f30cd192ec9a9
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanH0) - ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanP6) / (13 : Rat))) = q11EdgeS004G024082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanH0) + ((q11EdgeS004G024082P02AtanDown * q11EdgeS004G024082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P02AtanUp - q11EdgeS004G024082P02AtanDown)) = q11EdgeS004G024082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b0db0abe57ea2ab2 : q11EdgeS004G024082P02AtanShifted.lo = N3.frac (98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1061b7b04fdaa34 : q11EdgeS004G024082P02AtanShifted.hi = N3.frac (19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanShifted_exact : atanS q11EdgeS004G024082P02AtanReduced = q11EdgeS004G024082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082P02AtanReduced q11EdgeS004G024082P02AtanRatio q11EdgeS004G024082P02AtanIndex q11EdgeS004G024082P02AtanSeries q11EdgeS004G024082P02AtanShifted
    q11EdgeS004G024082P02AtanIndex_exact q11EdgeS004G024082P02AtanRatio_exact q11EdgeS004G024082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082P02AtanSeries.lo = N3.frac (64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f77537176e431e2
  have hBridge9 : q11EdgeS004G024082P02AtanSeries.hi = N3.frac (64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b9f30cd192ec9a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (64170303604991192669242129035076656162621642609724539661520749593339399704790748644546411911058470463411817119349194600109294673309405418845911628086910391 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G024082P02AtanSeries.lo) = N3.frac (98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (64170303606898462145446150848277670061425869289870835883374478894677436013009713499778193511236547387148597815858804214991847699435777607045517588848829001 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G024082P02AtanSeries.hi) = N3.frac (19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082P02AtanShifted.lo = N3.frac (98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0db0abe57ea2ab2
  have hBridge21 : q11EdgeS004G024082P02AtanShifted.hi = N3.frac (19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1061b7b04fdaa34
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G024082P02AtanSeries.lo) = q11EdgeS004G024082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G024082P02AtanSeries.hi) = q11EdgeS004G024082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f9cca5fd3c56b34e : q11EdgeS004G024082P02AtanPositive.lo = N3.frac (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63ebfcf38c3f6aee : q11EdgeS004G024082P02AtanPositive.hi = N3.frac (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G024082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P02AtanPositive_exact : atanP q11EdgeS004G024082P02AtanMagnitude = q11EdgeS004G024082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082P02AtanMagnitude q11EdgeS004G024082P02AtanReduced q11EdgeS004G024082P02AtanShifted q11EdgeS004G024082P02AtanPositive
    q11EdgeS004G024082P02AtanReduced_exact q11EdgeS004G024082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P02AtanMagnitude = N3.frac (8954637468094803382949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (1 : Int) * 4825266453950000000000 < (8954637468094803382949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4129371014144803382948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082P02AtanShifted.lo = N3.frac (98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0db0abe57ea2ab2
  have hBridge24 : q11EdgeS004G024082P02AtanShifted.hi = N3.frac (19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1061b7b04fdaa34
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (19769086032607385499723157435104224308737168871517004725085171937689527131595827273574085148915768212828574501224455495444413646219427632762343946315528865411940511794277 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P02AtanShifted.hi) = N3.frac (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (98845430162855036107023657776007533761168461113306885527402464258672868227201248962733469648358179173104244991430230658095967970224692840621893633708202853269945365604871 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P02AtanShifted.lo) = N3.frac (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082P02AtanPositive.lo = N3.frac (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9cca5fd3c56b34e
  have hBridge46 : q11EdgeS004G024082P02AtanPositive.hi = N3.frac (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63ebfcf38c3f6aee
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P02AtanShifted.hi) = q11EdgeS004G024082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P02AtanShifted.lo) = q11EdgeS004G024082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082P02AtanValue_exact : atanI q11EdgeS004G024082P02AtanArgument = q11EdgeS004G024082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082P02AtanArgument q11EdgeS004G024082P02AtanMagnitude q11EdgeS004G024082P02AtanPositive q11EdgeS004G024082P02AtanValue
    q11EdgeS004G024082P02AtanMagnitude_exact q11EdgeS004G024082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P02AtanArgument = N3.frac (8954637468094803382949) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (8954637468094803382949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8954637468094803382949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P02AtanPositive.lo = N3.frac (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9cca5fd3c56b34e
  have hBridge10 : q11EdgeS004G024082P02AtanPositive.hi = N3.frac (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63ebfcf38c3f6aee
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1183677772335 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12589015315556426830101274138453096368721572157639189860572121334890624911096016846246723955590376656371070703502466451321746201052441637153950822213794839329442986196992 rfl
  have hInt13 : (43060159243164361814656640275034117859582690107247987022657293141174994228497221914274780811641651902966447270688123428194445987731668546184877657359099346782842799111067 : Int) * 1099511627776 < ((1183677772335 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27409324509932318432144854847440784873574066124698552501156084957397338104053876091230734081741533271705559799569892326513049621731143304818483944839005160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS004G024082P02AtanPositive.lo) = N3.frac (1183677772335) 1099511627776 := root129_rdn_cert (1183677772335 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1183677772337 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62945078597708437415004503099851633545289065302604152287345004448054959831470597366241360399253171661804515985855863238734925320573834584738078323367201841973199995142143 rfl
  have hInt17 : (215300796216003700465875289270321395711986987005165420242367252092708182132307202133818059229807668729307800319065961708300245962107597023560084280234527831253282058098169 : Int) * 1099511627776 ≤ (1183677772337 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137046620529735288896226141829617772666189126109084559521296027013384855244278867321145929787406377978578636529505930650439053793344090125124095511896798158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS004G024082P02AtanPositive.hi) = N3.frac (1183677772337) 1099511627776 := root129_rup_cert (1183677772337 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082P02AtanValue.lo = N3.frac (1183677772335) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G024082P02AtanValue.hi = N3.frac (1183677772337) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1183677772335 : Int) * 1099511627776 = (1183677772335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082P02AtanPositive.lo) = q11EdgeS004G024082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1183677772337 : Int) * 1099511627776 = (1183677772337 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082P02AtanPositive.hi) = q11EdgeS004G024082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082P02 : EV := ⟨⟨((212078175427 : Rat) / 1099511627776), ((53019543869 : Rat) / 274877906944)⟩, ⟨((1202254981921 : Rat) / 2199023255552), ((601127490991 : Rat) / 1099511627776)⟩, ⟨((1183677772335 : Rat) / 1099511627776), ((1183677772337 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G024082P02AtU_exact : edge q11EdgeS004G024082P02U q11EdgeS004G024082Y = q11EdgeS004G024082P02 := by
  refine q11Edge082_exact q11EdgeS004G024082P02U q11EdgeS004G024082Y q11EdgeS004G024082P02LogArgument q11EdgeS004G024082P02AtanArgument q11EdgeS004G024082P02LogValue q11EdgeS004G024082P02AtanValue q11EdgeS004G024082P02
    q11EdgeS004G024082P02LogArgument_exact q11EdgeS004G024082P02AtanArgument_exact q11EdgeS004G024082P02LogValue_exact q11EdgeS004G024082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P02U = N3.frac (8954637468094803382949) (5887976825446319005000) := rfl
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
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (8954637468094803382949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8954637468094803382949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082P02LogValue.lo = N3.frac (1202254981921) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082P02LogValue.hi = N3.frac (601127490991) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1202254981921 : Int) * (2199023255552 : Int) = (1202254981921 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.lo) = N3.frac (1202254981921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (601127490991 : Int) * (1099511627776 : Int) = (601127490991 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.hi) = N3.frac (601127490991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082P02AtanValue.lo = N3.frac (1183677772335) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G024082P02AtanValue.hi = N3.frac (1183677772337) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1202254981921 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-996768273631 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.lo) - (1 : Rat)) = N3.frac (-996768273631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8954637468094803382949 : Int) * (-996768273631 : Int) * (12947797967307694453789829365760000 : Int) = (-8925698530064326010664453311717819 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.lo) - (1 : Rat))) = N3.frac (-8925698530064326010664453311717819) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (1183677772335 : Int) * (10115467161959136292023304192 : Int) = (8924313511147407596051953125 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082P02AtanValue.lo) = N3.frac (8924313511147407596051953125) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8925698530064326010664453311717819 : Int) * 10115467161959136292023304192 + (8924313511147407596051953125 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (2497422764204355712282046688282181 : Int) * 12947797967307694453789829365760000 * 10115467161959136292023304192 := rfl
  have hBridge57 : ((q11EdgeS004G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P02AtanValue.lo)) = N3.frac (2497422764204355712282046688282181) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((601127490991 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-498384136785 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.hi) - (1 : Rat)) = N3.frac (-498384136785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8954637468094803382949 : Int) * (-498384136785 : Int) * (1294779796730769445378982936576000 : Int) = (-892569852951809312511067030535793 : Int) * 5887976825446319005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.hi) - (1 : Rat))) = N3.frac (-892569852951809312511067030535793) (1294779796730769445378982936576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (1183677772337 : Int) * (10115467161959136292023304192 : Int) = (8924313511162486553720546875 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082P02AtanValue.hi) = N3.frac (8924313511162486553720546875) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1294779796730769445378982936576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-892569852951809312511067030535793 : Int) * 10115467161959136292023304192 + (8924313511162486553720546875 : Int) * 1294779796730769445378982936576000) * (1294779796730769445378982936576000 : Int) = (249742276476988966365162969464207 : Int) * 1294779796730769445378982936576000 * 10115467161959136292023304192 := rfl
  have hBridge77 : ((q11EdgeS004G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P02AtanValue.hi)) = N3.frac (249742276476988966365162969464207) (1294779796730769445378982936576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (212078175427 : Int) * 12947797967307694453789829365760000 ≤ (2497422764204355712282046688282181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11133339462802692633925469345939456 rfl
  have hInt80 : (2497422764204355712282046688282181 : Int) * 1099511627776 < ((212078175427 : Int)+1) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1814458504505001819864360019820543 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P02AtanValue.lo))) = N3.frac (212078175427) 1099511627776 := root129_rdn_cert (212078175427 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1294779796730769445378982936576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((212078175476 : Int)-1) * 1294779796730769445378982936576000 < (249742276476988966365162969464207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145019246499679474912297465413631 rfl
  have hInt84 : (249742276476988966365162969464207 : Int) * 1099511627776 ≤ (212078175476 : Int) * 1294779796730769445378982936576000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149760550231089970466685471162368 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P02AtanValue.hi))) = N3.frac (212078175476) 1099511627776 := root129_rup_cert (212078175476 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082P02.g.lo = N3.frac (212078175427) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (212078175427 : Int) * 1099511627776 = (212078175427 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P02AtanValue.lo))) = q11EdgeS004G024082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082P02.g.hi = N3.frac (53019543869) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (212078175476 : Int) * 274877906944 = (53019543869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P02AtanValue.hi))) = q11EdgeS004G024082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082P02.l.lo = N3.frac (1202254981921) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1202254981921 : Int) * 2199023255552 = (1202254981921 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.lo) = q11EdgeS004G024082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082P02.l.hi = N3.frac (601127490991) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (601127490991 : Int) * 1099511627776 = (601127490991 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P02LogValue.hi) = q11EdgeS004G024082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082P02.a.lo = N3.frac (1183677772335) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1183677772335 : Int) * 1099511627776 = (1183677772335 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G024082P02AtanValue.lo = q11EdgeS004G024082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082P02.a.hi = N3.frac (1183677772337) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1183677772337 : Int) * 1099511627776 = (1183677772337 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G024082P02AtanValue.hi = q11EdgeS004G024082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082P02_exact : edge (q11EdgeS004G024082X - pinnedEdge 2) q11EdgeS004G024082Y = q11EdgeS004G024082P02 := by
  rw [q11EdgeS004G024082P02U_exact]
  exact q11EdgeS004G024082P02AtU_exact

end Li2Lean.P0.Q11Data
end
