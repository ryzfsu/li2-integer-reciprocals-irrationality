/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G009.Coordinates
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
def q11EdgeS003G009082P06U : Rat := ((6970821518778139682121 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082P06LogArgument : Rat := ((49987006069437094457105494724247370927058641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082P06AtanArgument : Rat := ((6970821518778139682121 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082P06U_exact : q11EdgeS003G009082X - pinnedEdge 6 = q11EdgeS003G009082P06U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (32 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (6970821518778139682121 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 6) = N3.frac (6970821518778139682121) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P06U = N3.frac (6970821518778139682121) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6970821518778139682121 : Int) * 5053189428987880645000 = (6970821518778139682121 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 6) = q11EdgeS003G009082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P06LogArgument_exact : q11EdgeS003G009082P06U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P06LogArgument := by
  have hBridge1 : q11EdgeS003G009082P06U = N3.frac (6970821518778139682121) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6970821518778139682121 : Int) * (6970821518778139682121 : Int) * (25534723405234863247855550288765616025000000 : Int) = (48592352646660370004882994724247370927058641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082P06U * q11EdgeS003G009082P06U) = N3.frac (48592352646660370004882994724247370927058641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06U ^ 2) = (q11EdgeS003G009082P06U * q11EdgeS003G009082P06U) := pow_two q11EdgeS003G009082P06U
  have hBridge8 : (q11EdgeS003G009082P06U ^ 2) = N3.frac (48592352646660370004882994724247370927058641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48592352646660370004882994724247370927058641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (49987006069437094457105494724247370927058641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P06U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (49987006069437094457105494724247370927058641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P06LogArgument = N3.frac (49987006069437094457105494724247370927058641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49987006069437094457105494724247370927058641 : Int) * 25534723405234863247855550288765616025000000 = (49987006069437094457105494724247370927058641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082P06U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P06AtanArgument_exact : q11EdgeS003G009082P06U / q11EdgeS003G009082Y = q11EdgeS003G009082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P06U = N3.frac (6970821518778139682121) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6970821518778139682121 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (6970821518778139682121 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P06U / q11EdgeS003G009082Y) = N3.frac (6970821518778139682121) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P06AtanArgument = N3.frac (6970821518778139682121) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6970821518778139682121 : Int) * 1180954454150000000000 = (6970821518778139682121 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P06U / q11EdgeS003G009082Y) = q11EdgeS003G009082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P06LogK : Int := 1
def q11EdgeS003G009082P06LogDown : Rat := ((1076206966075 : Rat) / 1099511627776)
def q11EdgeS003G009082P06LogUp : Rat := ((269051741519 : Rat) / 274877906944)
def q11EdgeS003G009082P06LogY : Rat := ((-23304661701 : Rat) / 2175718593851)
theorem q11EdgeS003G009082P06LogK_exact : logRed q11EdgeS003G009082P06LogArgument = q11EdgeS003G009082P06LogK := by
  have hBridge1 : q11EdgeS003G009082P06LogArgument = N3.frac (49987006069437094457105494724247370927058641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2540888217030500057485220209945327972193039 : Int) * 49987006069437094457105494724247370927058641 + (4974065812689643208437632165517149775829541 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P06LogArgument.num = (49987006069437094457105494724247370927058641 : Int) ∧ q11EdgeS003G009082P06LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-2540888217030500057485220209945327972193039) (4974065812689643208437632165517149775829541) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49987006069437094457105494724247370927058641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49987006069437094457105494724247370927058641 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49987006069437094457105494724247370927058641 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51069446810469726495711100577531232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49987006069437094457105494724247370927058641 : Int) * 1 * (51069446810469726495711100577531232050000000 : Int) = (49987006069437094457105494724247370927058641 : Int) * 25534723405234863247855550288765616025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P06LogArgument / pow2z (1 : Int)) = N3.frac (49987006069437094457105494724247370927058641) (51069446810469726495711100577531232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51069446810469726495711100577531232050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51069446810469726495711100577531232049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49987006069437094457105494724247370927058641 : Int) * 3 ≤ (4 : Int) * 51069446810469726495711100577531232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54316769033567622611527918137382815418824077 rfl
  have hBridge42 : (q11EdgeS003G009082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51069446810469726495711100577531232050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51069446810469726495711100577531232049999999 rfl
  have hInt45 : (2 : Int) * 51069446810469726495711100577531232050000000 ≤ (49987006069437094457105494724247370927058641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47822124587371830379894283017679648681175923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49987006069437094457105494724247370927058641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G009082P06LogDown_exact : rdn (q11EdgeS003G009082P06LogArgument / pow2z q11EdgeS003G009082P06LogK) = q11EdgeS003G009082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogArgument = N3.frac (49987006069437094457105494724247370927058641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51069446810469726495711100577531232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49987006069437094457105494724247370927058641 : Int) * 1 * (51069446810469726495711100577531232050000000 : Int) = (49987006069437094457105494724247370927058641 : Int) * 25534723405234863247855550288765616025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P06LogArgument / pow2z q11EdgeS003G009082P06LogK) = N3.frac (49987006069437094457105494724247370927058641) (51069446810469726495711100577531232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51069446810469726495711100577531232050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1076206966075 : Int) * 51069446810469726495711100577531232050000000 ≤ (49987006069437094457105494724247370927058641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31361512983644461366939506411401825966412416 rfl
  have hInt18 : (49987006069437094457105494724247370927058641 : Int) * 1099511627776 < ((1076206966075 : Int)+1) * 51069446810469726495711100577531232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19707933826825265128771594166129406083587583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P06LogArgument / pow2z q11EdgeS003G009082P06LogK)) = N3.frac (1076206966075) 1099511627776 := root129_rdn_cert (1076206966075 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P06LogDown = N3.frac (1076206966075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1076206966075 : Int) * 1099511627776 = (1076206966075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P06LogArgument / pow2z q11EdgeS003G009082P06LogK)) = q11EdgeS003G009082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P06LogUp_exact : rup (q11EdgeS003G009082P06LogArgument / pow2z q11EdgeS003G009082P06LogK) = q11EdgeS003G009082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogArgument = N3.frac (49987006069437094457105494724247370927058641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51069446810469726495711100577531232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49987006069437094457105494724247370927058641 : Int) * 1 * (51069446810469726495711100577531232050000000 : Int) = (49987006069437094457105494724247370927058641 : Int) * 25534723405234863247855550288765616025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P06LogArgument / pow2z q11EdgeS003G009082P06LogK) = N3.frac (49987006069437094457105494724247370927058641) (51069446810469726495711100577531232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51069446810469726495711100577531232050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1076206966076 : Int)-1) * 51069446810469726495711100577531232050000000 < (49987006069437094457105494724247370927058641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31361512983644461366939506411401825966412415 rfl
  have hInt18 : (49987006069437094457105494724247370927058641 : Int) * 1099511627776 ≤ (1076206966076 : Int) * 51069446810469726495711100577531232050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19707933826825265128771594166129406083587584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P06LogArgument / pow2z q11EdgeS003G009082P06LogK)) = N3.frac (1076206966076) 1099511627776 := root129_rup_cert (1076206966076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P06LogUp = N3.frac (269051741519) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1076206966076 : Int) * 274877906944 = (269051741519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P06LogArgument / pow2z q11EdgeS003G009082P06LogK)) = q11EdgeS003G009082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P06LogY_exact : logCoordinate q11EdgeS003G009082P06LogDown = q11EdgeS003G009082P06LogY := by
  have hBridge1 : q11EdgeS003G009082P06LogDown = N3.frac (1076206966075) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1076206966075 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-23304661701 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P06LogDown - (1 : Rat)) = N3.frac (-23304661701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1076206966075 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2175718593851 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P06LogDown + (1 : Rat)) = N3.frac (2175718593851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-23304661701 : Int) * 1099511627776 * (2175718593851 : Int) = (-23304661701 : Int) * 1099511627776 * (2175718593851 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P06LogDown - (1 : Rat)) / (q11EdgeS003G009082P06LogDown + (1 : Rat))) = N3.frac (-23304661701) (2175718593851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P06LogDown = ((q11EdgeS003G009082P06LogDown - (1 : Rat)) / (q11EdgeS003G009082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P06LogDown = N3.frac (-23304661701) (2175718593851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt23 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-23304661701 : Int) * 2175718593851 = (-23304661701 : Int) * 2175718593851 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P06LogDown = q11EdgeS003G009082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P06LogH0 : Rat := ((915175893687729537900753114973047100736961811799507822821132992289830551690392179185304446052873451646138204257833621192138412 : Rat) / 915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385)
def q11EdgeS003G009082P06LogH1 : Rat := ((193335859409050985797462880170240561030907994196845953433314838781002654128328094760627049283376983681 : Rat) / 579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155)
def q11EdgeS003G009082P06LogH2 : Rat := ((8168506466610736458349484622476312359242103229636038235390019092730723489632 : Rat) / 40839185238747620568030013057823070908865919077630930077530907295737982981385)
def q11EdgeS003G009082P06LogH3 : Rat := ((246514423288120637520499647366603274067866581747271 : Rat) / 1725446978138672862247811964797531086096109042650877)
def q11EdgeS003G009082P06LogH4 : Rat := ((52076153361231682151032820 : Rat) / 468641388563268296806009899)
def q11EdgeS003G009082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P06LogP1 : Rat := ((543107256998056213401 : Rat) / 4733751399628972695010201)
def q11EdgeS003G009082P06LogP2 : Rat := ((294965492603952679784051280420342451986801 : Rat) / 22408402313489257951270285257110793325923494060401)
def q11EdgeS003G009082P06LogP3 : Rat := ((160197899597213177303624446423035619006395838569694255291320201 : Rat) / 106075805814928884592285748202137846516534854747093324876703655313605150601)
def q11EdgeS003G009082P06LogP4 : Rat := ((87004641827092463039201118783169340498774819220677148393625511252836103952278213601 : Rat) / 502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801)
def q11EdgeS003G009082P06LogP5 : Rat := ((47252852368810537429760105888868776338432072176803657277124107836997386242290892970093393129882716667001 : Rat) / 2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001)
def q11EdgeS003G009082P06LogP6 : Rat := ((25663367035358793874973821949107112352500742290053680780777891348254390888146757881292213771778236135378790835157969510680401 : Rat) / 11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201)
theorem q11EdgeS003G009082P06LogH6_exact : hsum (q11EdgeS003G009082P06LogY ^ 2) 6 0 = q11EdgeS003G009082P06LogH6 := by
  have hBridge1 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt2 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge6 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge8 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P06LogH5_exact : hsum (q11EdgeS003G009082P06LogY ^ 2) 5 1 = q11EdgeS003G009082P06LogH5 := by
  have hBridge1 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt2 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge6 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge8 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (543107256998056213401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4733751399628972695010201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH6)) = q11EdgeS003G009082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 5 0 q11EdgeS003G009082P06LogH6 q11EdgeS003G009082P06LogH5 q11EdgeS003G009082P06LogH6_exact hBridge32
theorem q11EdgeS003G009082P06LogH4_exact : hsum (q11EdgeS003G009082P06LogY ^ 2) 4 2 = q11EdgeS003G009082P06LogH4 := by
  have hBridge1 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt2 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge6 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge8 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogH4 = N3.frac (52076153361231682151032820) (468641388563268296806009899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52071265395918699645112211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (543107256998056213401 : Int) * (1 : Int) * (52071265395918699645112211 : Int) = (543107256998056213401 : Int) * 4733751399628972695010201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH5) = N3.frac (543107256998056213401) (52071265395918699645112211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52071265395918699645112211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (468641388563268296806009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52071265395918699645112211 + (543107256998056213401 : Int) * 9) * (468641388563268296806009899 : Int) = (52076153361231682151032820 : Int) * 9 * 52071265395918699645112211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH5)) = N3.frac (52076153361231682151032820) (468641388563268296806009899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (468641388563268296806009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (468641388563268296806009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52076153361231682151032820 : Int) * 468641388563268296806009899 = (52076153361231682151032820 : Int) * 468641388563268296806009899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH5)) = q11EdgeS003G009082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 4 1 q11EdgeS003G009082P06LogH5 q11EdgeS003G009082P06LogH4 q11EdgeS003G009082P06LogH5_exact hBridge32
theorem q11EdgeS003G009082P06LogH3_exact : hsum (q11EdgeS003G009082P06LogY ^ 2) 3 3 = q11EdgeS003G009082P06LogH3 := by
  have hBridge1 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt2 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge6 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge8 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogH3 = N3.frac (246514423288120637520499647366603274067866581747271) (1725446978138672862247811964797531086096109042650877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P06LogH4 = N3.frac (52076153361231682151032820) (468641388563268296806009899) := rfl
  have hInt19 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (468641388563268296806009899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (246492425448381837463973137828218726585158434664411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (543107256998056213401 : Int) * (52076153361231682151032820 : Int) * (246492425448381837463973137828218726585158434664411 : Int) = (3142548534114293789501362626363926101163868980 : Int) * 4733751399628972695010201 * 468641388563268296806009899 := rfl
  have hBridge23 : ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH4) = N3.frac (3142548534114293789501362626363926101163868980) (246492425448381837463973137828218726585158434664411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246492425448381837463973137828218726585158434664411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1725446978138672862247811964797531086096109042650877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 246492425448381837463973137828218726585158434664411 + (3142548534114293789501362626363926101163868980 : Int) * 7) * (1725446978138672862247811964797531086096109042650877 : Int) = (246514423288120637520499647366603274067866581747271 : Int) * 7 * 246492425448381837463973137828218726585158434664411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH4)) = N3.frac (246514423288120637520499647366603274067866581747271) (1725446978138672862247811964797531086096109042650877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1725446978138672862247811964797531086096109042650877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1725446978138672862247811964797531086096109042650877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (246514423288120637520499647366603274067866581747271 : Int) * 1725446978138672862247811964797531086096109042650877 = (246514423288120637520499647366603274067866581747271 : Int) * 1725446978138672862247811964797531086096109042650877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH4)) = q11EdgeS003G009082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 3 2 q11EdgeS003G009082P06LogH4 q11EdgeS003G009082P06LogH3 q11EdgeS003G009082P06LogH4_exact hBridge32
theorem q11EdgeS003G009082P06LogH2_exact : hsum (q11EdgeS003G009082P06LogY ^ 2) 2 4 = q11EdgeS003G009082P06LogH2 := by
  have hBridge1 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt2 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge6 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge8 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogH2 = N3.frac (8168506466610736458349484622476312359242103229636038235390019092730723489632) (40839185238747620568030013057823070908865919077630930077530907295737982981385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P06LogH3 = N3.frac (246514423288120637520499647366603274067866581747271) (1725446978138672862247811964797531086096109042650877) := rfl
  have hInt19 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1725446978138672862247811964797531086096109042650877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8167837047749524113606002611564614181773183815526186015506181459147596596277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (543107256998056213401 : Int) * (246514423288120637520499647366603274067866581747271 : Int) * (8167837047749524113606002611564614181773183815526186015506181459147596596277 : Int) = (133883772242468948696402182339635493783882821970443976767526716625378671 : Int) * 4733751399628972695010201 * 1725446978138672862247811964797531086096109042650877 := rfl
  have hBridge23 : ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH3) = N3.frac (133883772242468948696402182339635493783882821970443976767526716625378671) (8167837047749524113606002611564614181773183815526186015506181459147596596277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8167837047749524113606002611564614181773183815526186015506181459147596596277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40839185238747620568030013057823070908865919077630930077530907295737982981385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8167837047749524113606002611564614181773183815526186015506181459147596596277 + (133883772242468948696402182339635493783882821970443976767526716625378671 : Int) * 5) * (40839185238747620568030013057823070908865919077630930077530907295737982981385 : Int) = (8168506466610736458349484622476312359242103229636038235390019092730723489632 : Int) * 5 * 8167837047749524113606002611564614181773183815526186015506181459147596596277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH3)) = N3.frac (8168506466610736458349484622476312359242103229636038235390019092730723489632) (40839185238747620568030013057823070908865919077630930077530907295737982981385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40839185238747620568030013057823070908865919077630930077530907295737982981385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40839185238747620568030013057823070908865919077630930077530907295737982981385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8168506466610736458349484622476312359242103229636038235390019092730723489632 : Int) * 40839185238747620568030013057823070908865919077630930077530907295737982981385 = (8168506466610736458349484622476312359242103229636038235390019092730723489632 : Int) * 40839185238747620568030013057823070908865919077630930077530907295737982981385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH3)) = q11EdgeS003G009082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 2 3 q11EdgeS003G009082P06LogH3 q11EdgeS003G009082P06LogH2 q11EdgeS003G009082P06LogH3_exact hBridge32
theorem q11EdgeS003G009082P06LogH1_exact : hsum (q11EdgeS003G009082P06LogY ^ 2) 1 5 = q11EdgeS003G009082P06LogH1 := by
  have hBridge1 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt2 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge6 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge8 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogH1 = N3.frac (193335859409050985797462880170240561030907994196845953433314838781002654128328094760627049283376983681) (579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P06LogH2 = N3.frac (8168506466610736458349484622476312359242103229636038235390019092730723489632) (40839185238747620568030013057823070908865919077630930077530907295737982981385) := rfl
  have hInt19 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40839185238747620568030013057823070908865919077630930077530907295737982981385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193322550283628430273469158848589962440598887843084554522433892423671070500885808662604681446968108385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (543107256998056213401 : Int) * (8168506466610736458349484622476312359242103229636038235390019092730723489632 : Int) * (193322550283628430273469158848589962440598887843084554522433892423671070500885808662604681446968108385 : Int) = (4436375140851841331240440550199530103035451253799636960315452443861209147428699340789278802958432 : Int) * 4733751399628972695010201 * 40839185238747620568030013057823070908865919077630930077530907295737982981385 := rfl
  have hBridge23 : ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH2) = N3.frac (4436375140851841331240440550199530103035451253799636960315452443861209147428699340789278802958432) (193322550283628430273469158848589962440598887843084554522433892423671070500885808662604681446968108385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193322550283628430273469158848589962440598887843084554522433892423671070500885808662604681446968108385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 193322550283628430273469158848589962440598887843084554522433892423671070500885808662604681446968108385 + (4436375140851841331240440550199530103035451253799636960315452443861209147428699340789278802958432 : Int) * 3) * (579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155 : Int) = (193335859409050985797462880170240561030907994196845953433314838781002654128328094760627049283376983681 : Int) * 3 * 193322550283628430273469158848589962440598887843084554522433892423671070500885808662604681446968108385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH2)) = N3.frac (193335859409050985797462880170240561030907994196845953433314838781002654128328094760627049283376983681) (579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193335859409050985797462880170240561030907994196845953433314838781002654128328094760627049283376983681 : Int) * 579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155 = (193335859409050985797462880170240561030907994196845953433314838781002654128328094760627049283376983681 : Int) * 579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH2)) = q11EdgeS003G009082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 1 4 q11EdgeS003G009082P06LogH2 q11EdgeS003G009082P06LogH1 q11EdgeS003G009082P06LogH2_exact hBridge32
theorem q11EdgeS003G009082P06LogH0_exact : hsum (q11EdgeS003G009082P06LogY ^ 2) 0 6 = q11EdgeS003G009082P06LogH0 := by
  have hBridge1 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt2 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge6 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge8 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P06LogH0 = N3.frac (915175893687729537900753114973047100736961811799507822821132992289830551690392179185304446052873451646138204257833621192138412) (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P06LogH1 = N3.frac (193335859409050985797462880170240561030907994196845953433314838781002654128328094760627049283376983681) (579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155) := rfl
  have hInt19 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (543107256998056213401 : Int) * (193335859409050985797462880170240561030907994196845953433314838781002654128328094760627049283376983681 : Int) * (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 : Int) = (35000702761003839405660187014359398818987558835494267745598518525132173256528546362200717386475926777562577427551943503027 : Int) * 4733751399628972695010201 * 579967650850885290820407476545769887321796663529253663567301677271013211502657425987814044340904325155 := rfl
  have hBridge23 : ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH1) = N3.frac (35000702761003839405660187014359398818987558835494267745598518525132173256528546362200717386475926777562577427551943503027) (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 + (35000702761003839405660187014359398818987558835494267745598518525132173256528546362200717386475926777562577427551943503027 : Int) * 1) * (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 : Int) = (915175893687729537900753114973047100736961811799507822821132992289830551690392179185304446052873451646138204257833621192138412 : Int) * 1 * 915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH1)) = N3.frac (915175893687729537900753114973047100736961811799507822821132992289830551690392179185304446052873451646138204257833621192138412) (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (915175893687729537900753114973047100736961811799507822821132992289830551690392179185304446052873451646138204257833621192138412 : Int) * 915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 = (915175893687729537900753114973047100736961811799507822821132992289830551690392179185304446052873451646138204257833621192138412 : Int) * 915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P06LogY ^ 2) * q11EdgeS003G009082P06LogH1)) = q11EdgeS003G009082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 0 5 q11EdgeS003G009082P06LogH1 q11EdgeS003G009082P06LogH0 q11EdgeS003G009082P06LogH1_exact hBridge32
theorem q11EdgeS003G009082P06LogP0_exact : (q11EdgeS003G009082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P06LogP0 := by
  have hBridge1 : q11EdgeS003G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P06LogP1_exact : (q11EdgeS003G009082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P06LogP1 := by
  have hBridge1 : q11EdgeS003G009082P06LogP1 = N3.frac (543107256998056213401) (4733751399628972695010201) := rfl
  have hBridge2 : q11EdgeS003G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt4 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge8 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge10 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (543107256998056213401 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 1 * 4733751399628972695010201 := rfl
  have hBridge15 : (q11EdgeS003G009082P06LogP0 * (q11EdgeS003G009082P06LogY ^ 2)) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (543107256998056213401 : Int) * 4733751399628972695010201 = (543107256998056213401 : Int) * 4733751399628972695010201 := rfl
  have hBridge19 : (q11EdgeS003G009082P06LogP0 * (q11EdgeS003G009082P06LogY ^ 2)) = q11EdgeS003G009082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 0 q11EdgeS003G009082P06LogP0 q11EdgeS003G009082P06LogP1 q11EdgeS003G009082P06LogP0_exact hBridge19
theorem q11EdgeS003G009082P06LogP2_exact : (q11EdgeS003G009082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P06LogP2 := by
  have hBridge1 : q11EdgeS003G009082P06LogP2 = N3.frac (294965492603952679784051280420342451986801) (22408402313489257951270285257110793325923494060401) := rfl
  have hBridge2 : q11EdgeS003G009082P06LogP1 = N3.frac (543107256998056213401) (4733751399628972695010201) := rfl
  have hBridge3 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt4 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge8 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge10 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge9.trans hBridge8
  have hInt11 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22408402313489257951270285257110793325923494060401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (543107256998056213401 : Int) * (543107256998056213401 : Int) * (22408402313489257951270285257110793325923494060401 : Int) = (294965492603952679784051280420342451986801 : Int) * 4733751399628972695010201 * 4733751399628972695010201 := rfl
  have hBridge15 : (q11EdgeS003G009082P06LogP1 * (q11EdgeS003G009082P06LogY ^ 2)) = N3.frac (294965492603952679784051280420342451986801) (22408402313489257951270285257110793325923494060401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22408402313489257951270285257110793325923494060401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22408402313489257951270285257110793325923494060401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294965492603952679784051280420342451986801 : Int) * 22408402313489257951270285257110793325923494060401 = (294965492603952679784051280420342451986801 : Int) * 22408402313489257951270285257110793325923494060401 := rfl
  have hBridge19 : (q11EdgeS003G009082P06LogP1 * (q11EdgeS003G009082P06LogY ^ 2)) = q11EdgeS003G009082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 1 q11EdgeS003G009082P06LogP1 q11EdgeS003G009082P06LogP2 q11EdgeS003G009082P06LogP1_exact hBridge19
theorem q11EdgeS003G009082P06LogP3_exact : (q11EdgeS003G009082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P06LogP3 := by
  have hBridge1 : q11EdgeS003G009082P06LogP3 = N3.frac (160197899597213177303624446423035619006395838569694255291320201) (106075805814928884592285748202137846516534854747093324876703655313605150601) := rfl
  have hBridge2 : q11EdgeS003G009082P06LogP2 = N3.frac (294965492603952679784051280420342451986801) (22408402313489257951270285257110793325923494060401) := rfl
  have hBridge3 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt4 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge8 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge10 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge9.trans hBridge8
  have hInt11 : (22408402313489257951270285257110793325923494060401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106075805814928884592285748202137846516534854747093324876703655313605150601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (294965492603952679784051280420342451986801 : Int) * (543107256998056213401 : Int) * (106075805814928884592285748202137846516534854747093324876703655313605150601 : Int) = (160197899597213177303624446423035619006395838569694255291320201 : Int) * 22408402313489257951270285257110793325923494060401 * 4733751399628972695010201 := rfl
  have hBridge15 : (q11EdgeS003G009082P06LogP2 * (q11EdgeS003G009082P06LogY ^ 2)) = N3.frac (160197899597213177303624446423035619006395838569694255291320201) (106075805814928884592285748202137846516534854747093324876703655313605150601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106075805814928884592285748202137846516534854747093324876703655313605150601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106075805814928884592285748202137846516534854747093324876703655313605150601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160197899597213177303624446423035619006395838569694255291320201 : Int) * 106075805814928884592285748202137846516534854747093324876703655313605150601 = (160197899597213177303624446423035619006395838569694255291320201 : Int) * 106075805814928884592285748202137846516534854747093324876703655313605150601 := rfl
  have hBridge19 : (q11EdgeS003G009082P06LogP2 * (q11EdgeS003G009082P06LogY ^ 2)) = q11EdgeS003G009082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 2 q11EdgeS003G009082P06LogP2 q11EdgeS003G009082P06LogP3 q11EdgeS003G009082P06LogP2_exact hBridge19
theorem q11EdgeS003G009082P06LogP4_exact : (q11EdgeS003G009082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P06LogP4 := by
  have hBridge1 : q11EdgeS003G009082P06LogP4 = N3.frac (87004641827092463039201118783169340498774819220677148393625511252836103952278213601) (502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801) := rfl
  have hBridge2 : q11EdgeS003G009082P06LogP3 = N3.frac (160197899597213177303624446423035619006395838569694255291320201) (106075805814928884592285748202137846516534854747093324876703655313605150601) := rfl
  have hBridge3 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt4 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge8 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge10 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge9.trans hBridge8
  have hInt11 : (106075805814928884592285748202137846516534854747093324876703655313605150601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160197899597213177303624446423035619006395838569694255291320201 : Int) * (543107256998056213401 : Int) * (502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801 : Int) = (87004641827092463039201118783169340498774819220677148393625511252836103952278213601 : Int) * 106075805814928884592285748202137846516534854747093324876703655313605150601 * 4733751399628972695010201 := rfl
  have hBridge15 : (q11EdgeS003G009082P06LogP3 * (q11EdgeS003G009082P06LogY ^ 2)) = N3.frac (87004641827092463039201118783169340498774819220677148393625511252836103952278213601) (502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87004641827092463039201118783169340498774819220677148393625511252836103952278213601 : Int) * 502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801 = (87004641827092463039201118783169340498774819220677148393625511252836103952278213601 : Int) * 502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801 := rfl
  have hBridge19 : (q11EdgeS003G009082P06LogP3 * (q11EdgeS003G009082P06LogY ^ 2)) = q11EdgeS003G009082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 3 q11EdgeS003G009082P06LogP3 q11EdgeS003G009082P06LogP4 q11EdgeS003G009082P06LogP3_exact hBridge19
theorem q11EdgeS003G009082P06LogP5_exact : (q11EdgeS003G009082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P06LogP5 := by
  have hBridge1 : q11EdgeS003G009082P06LogP5 = N3.frac (47252852368810537429760105888868776338432072176803657277124107836997386242290892970093393129882716667001) (2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001) := rfl
  have hBridge2 : q11EdgeS003G009082P06LogP4 = N3.frac (87004641827092463039201118783169340498774819220677148393625511252836103952278213601) (502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801) := rfl
  have hBridge3 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt4 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge8 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge10 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge9.trans hBridge8
  have hInt11 : (502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87004641827092463039201118783169340498774819220677148393625511252836103952278213601 : Int) * (543107256998056213401 : Int) * (2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001 : Int) = (47252852368810537429760105888868776338432072176803657277124107836997386242290892970093393129882716667001 : Int) * 502136494243190727983036776230103798547010098293726115642685434866678105197105996526245925836280801 * 4733751399628972695010201 := rfl
  have hBridge15 : (q11EdgeS003G009082P06LogP4 * (q11EdgeS003G009082P06LogY ^ 2)) = N3.frac (47252852368810537429760105888868776338432072176803657277124107836997386242290892970093393129882716667001) (2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47252852368810537429760105888868776338432072176803657277124107836997386242290892970093393129882716667001 : Int) * 2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001 = (47252852368810537429760105888868776338432072176803657277124107836997386242290892970093393129882716667001 : Int) * 2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001 := rfl
  have hBridge19 : (q11EdgeS003G009082P06LogP4 * (q11EdgeS003G009082P06LogY ^ 2)) = q11EdgeS003G009082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 4 q11EdgeS003G009082P06LogP4 q11EdgeS003G009082P06LogP5 q11EdgeS003G009082P06LogP4_exact hBridge19
theorem q11EdgeS003G009082P06LogP6_exact : (q11EdgeS003G009082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P06LogP6 := by
  have hBridge1 : q11EdgeS003G009082P06LogP6 = N3.frac (25663367035358793874973821949107112352500742290053680780777891348254390888146757881292213771778236135378790835157969510680401) (11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201) := rfl
  have hBridge2 : q11EdgeS003G009082P06LogP5 = N3.frac (47252852368810537429760105888868776338432072176803657277124107836997386242290892970093393129882716667001) (2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001) := rfl
  have hBridge3 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hInt4 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge8 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge10 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge9.trans hBridge8
  have hInt11 : (2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47252852368810537429760105888868776338432072176803657277124107836997386242290892970093393129882716667001 : Int) * (543107256998056213401 : Int) * (11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201 : Int) = (25663367035358793874973821949107112352500742290053680780777891348254390888146757881292213771778236135378790835157969510680401 : Int) * 2376989332428489698860642739703981146332838504521226827411395827977416674070482209451798039832433703167170497871184595451001 * 4733751399628972695010201 := rfl
  have hBridge15 : (q11EdgeS003G009082P06LogP5 * (q11EdgeS003G009082P06LogY ^ 2)) = N3.frac (25663367035358793874973821949107112352500742290053680780777891348254390888146757881292213771778236135378790835157969510680401) (11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25663367035358793874973821949107112352500742290053680780777891348254390888146757881292213771778236135378790835157969510680401 : Int) * 11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201 = (25663367035358793874973821949107112352500742290053680780777891348254390888146757881292213771778236135378790835157969510680401 : Int) * 11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201 := rfl
  have hBridge19 : (q11EdgeS003G009082P06LogP5 * (q11EdgeS003G009082P06LogY ^ 2)) = q11EdgeS003G009082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06LogY ^ 2) 5 q11EdgeS003G009082P06LogP5 q11EdgeS003G009082P06LogP6 q11EdgeS003G009082P06LogP5_exact hBridge19
def q11EdgeS003G009082P06LogPositive : QI := ⟨((46160512513 : Rat) / 68719476736), ((369284100105 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082P06LogPositive_exact : logPos q11EdgeS003G009082P06LogArgument q11EdgeS003G009082P06LogK = q11EdgeS003G009082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P06LogArgument q11EdgeS003G009082P06LogK q11EdgeS003G009082P06LogDown q11EdgeS003G009082P06LogUp q11EdgeS003G009082P06LogY q11EdgeS003G009082P06LogH0 q11EdgeS003G009082P06LogP6 q11EdgeS003G009082P06LogPositive
    q11EdgeS003G009082P06LogDown_exact q11EdgeS003G009082P06LogUp_exact q11EdgeS003G009082P06LogY_exact q11EdgeS003G009082P06LogH0_exact q11EdgeS003G009082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P06LogDown = N3.frac (1076206966075) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P06LogUp = N3.frac (269051741519) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G009082P06LogY = N3.frac (-23304661701) (2175718593851) := rfl
  have hBridge7 : q11EdgeS003G009082P06LogH0 = N3.frac (915175893687729537900753114973047100736961811799507822821132992289830551690392179185304446052873451646138204257833621192138412) (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385) := rfl
  have hBridge8 : q11EdgeS003G009082P06LogP6 = N3.frac (25663367035358793874973821949107112352500742290053680780777891348254390888146757881292213771778236135378790835157969510680401) (11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1076206966075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1076206966074 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2175718593851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175718593850 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-23304661701 : Int) * 1 < (0 : Int) * 2175718593851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23304661700 rfl
  have hBridge16 : q11EdgeS003G009082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082P06LogY) = N3.frac (23304661701) (2175718593851) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-23304661701) (2175718593851))
  have hInt18 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-23304661701 : Int) * (915175893687729537900753114973047100736961811799507822821132992289830551690392179185304446052873451646138204257833621192138412 : Int) * (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 : Int) = (-21327864599302878215562109057568820415813762810543559849149551818844342349758783427929693905953420549577432413320450321026570012427358812 : Int) * 2175718593851 * 915140892984968534061347454786032741338142824240672328553387393771305419517135650638942245335486975719360641680406069248635385 := rfl
  have hBridge22 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0) = N3.frac (-21327864599302878215562109057568820415813762810543559849149551818844342349758783427929693905953420549577432413320450321026570012427358812) (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21327864599302878215562109057568820415813762810543559849149551818844342349758783427929693905953420549577432413320450321026570012427358812 : Int) * (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 : Int) = (-42655729198605756431124218115137640831627525621087119698299103637688684699517566855859387811906841099154864826640900642053140024854717624 : Int) * 1 * 1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) = N3.frac (-42655729198605756431124218115137640831627525621087119698299103637688684699517566855859387811906841099154864826640900642053140024854717624) (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24481352232988995124034016691169864115869616632377905351819086306907611326319784033652215198259479439283353871950617424587363983723394501404071117058062362875051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23304661701 : Int) * (25663367035358793874973821949107112352500742290053680780777891348254390888146757881292213771778236135378790835157969510680401 : Int) * (24481352232988995124034016691169864115869616632377905351819086306907611326319784033652215198259479439283353871950617424587363983723394501404071117058062362875051 : Int) = (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101 : Int) * 2175718593851 * 11252076579286500565866702003965133514164571930844300432317253557158726063788207997066305436842885642670085041663462520279964063792483793475890661201 := rfl
  have hBridge32 : ((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) = N3.frac (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101) (24481352232988995124034016691169864115869616632377905351819086306907611326319784033652215198259479439283353871950617424587363983723394501404071117058062362875051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2175718593851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-23304661701 : Int) * (-23304661701 : Int) * (4733751399628972695010201 : Int) = (543107256998056213401 : Int) * 2175718593851 * 2175718593851 := rfl
  have hBridge37 : (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) = N3.frac (543107256998056213401) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082P06LogY ^ 2) = (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogY) := pow_two q11EdgeS003G009082P06LogY
  have hBridge39 : (q11EdgeS003G009082P06LogY ^ 2) = N3.frac (543107256998056213401) (4733751399628972695010201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4733751399628972695010201 - (543107256998056213401 : Int) * 1) * (4733751399628972695010201 : Int) = (4733208292371974638796800 : Int) * 1 * 4733751399628972695010201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2)) = N3.frac (4733208292371974638796800) (4733751399628972695010201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24481352232988995124034016691169864115869616632377905351819086306907611326319784033652215198259479439283353871950617424587363983723394501404071117058062362875051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4733751399628972695010201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24478543466973123648313128531414292019592389477430008257679752652780635190955167586093684431600383594612856039703448589095278494450809469742558638492055555276800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4733208292371974638796800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101 : Int) * 4733751399628972695010201 * (24478543466973123648313128531414292019592389477430008257679752652780635190955167586093684431600383594612856039703448589095278494450809469742558638492055555276800 : Int) = (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101 : Int) * 24481352232988995124034016691169864115869616632377905351819086306907611326319784033652215198259479439283353871950617424587363983723394501404071117058062362875051 * (4733208292371974638796800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))) = N3.frac (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101) (24478543466973123648313128531414292019592389477430008257679752652780635190955167586093684431600383594612856039703448589095278494450809469742558638492055555276800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24478543466973123648313128531414292019592389477430008257679752652780635190955167586093684431600383594612856039703448589095278494450809469742558638492055555276800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101 : Int) * (12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400 : Int) = (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101 : Int) * 1 * 24478543466973123648313128531414292019592389477430008257679752652780635190955167586093684431600383594612856039703448589095278494450809469742558638492055555276800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2)))) = N3.frac (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101) (12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G009082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G009082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((269051741519 : Int) * 1099511627776 - (1076206966075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G009082P06LogUp - q11EdgeS003G009082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076206966075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1076206966075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1076206966075 : Int) = (1 : Int) * 1099511627776 * (1076206966075 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082P06LogUp - q11EdgeS003G009082P06LogDown) / q11EdgeS003G009082P06LogDown) = N3.frac (1) (1076206966075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42655729198605756431124218115137640831627525621087119698299103637688684699517566855859387811906841099154864826640900642053140024854717624 : Int) * 12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400 - (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101 : Int) * 1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635) * (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) = (-20189845116001413063999542796180565007294556036280662633002941334680166563677528219133970107837042063241553277803505839501035804866417544504890693960761885182097 : Int) * 1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 * 12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) = N3.frac (-20189845116001413063999542796180565007294556036280662633002941334680166563677528219133970107837042063241553277803505839501035804866417544504890693960761885182097) (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20189845116001413063999542796180565007294556036280662633002941334680166563677528219133970107837042063241553277803505839501035804866417544504890693960761885182097 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800) * (17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 : Int) = (12074444586474197929115023711237219981475302361995190791431297658982105289479678328376260159795912832973805010681853986338434264664643593731370712064460729561674382102263043187 : Int) * 942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) + ((q11EdgeS003G009082P06LogK : Rat) * L2.lo)) = N3.frac (12074444586474197929115023711237219981475302361995190791431297658982105289479678328376260159795912832973805010681853986338434264664643593731370712064460729561674382102263043187) (17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42655729198605756431124218115137640831627525621087119698299103637688684699517566855859387811906841099154864826640900642053140024854717624 : Int) * 12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400 + (598076086867631996411655810754949692388028060421085047725874301491203356536077123263470558676665014329496357903795736340479251636022101 : Int) * 1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635) * (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) = (-20189845116001413063999450692463187391967108641285806370750313578358861716580178434491540462520135507364570703337469633088829062427300359961494260156009937778543 : Int) * 1991089056860804209007435682497404956059070905668721435483021897358974263224478029207381411723326386562451914513646154724327111952802017635 * 12239271733486561824156564265707146009796194738715004128839876326390317595477583793046842215800191797306428019851724294547639247225404734871279319246027777638400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) = N3.frac (-20189845116001413063999450692463187391967108641285806370750313578358861716580178434491540462520135507364570703337469633088829062427300359961494260156009937778543) (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1076206966075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20189845116001413063999450692463187391967108641285806370750313578358861716580178434491540462520135507364570703337469633088829062427300359961494260156009937778543 : Int) * 1076206966075 + (1 : Int) * 942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800) * (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) = (-20189845115125722836017049309863908300546969746832862848549506197824205408109531319467686009567432944533210925482024146045378389248969137797688527158363574646639 : Int) * 942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 * 1076206966075 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) + ((q11EdgeS003G009082P06LogUp - q11EdgeS003G009082P06LogDown) / q11EdgeS003G009082P06LogDown)) = N3.frac (-20189845115125722836017049309863908300546969746832862848549506197824205408109531319467686009567432944533210925482024146045378389248969137797688527158363574646639) (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20189845115125722836017049309863908300546969746832862848549506197824205408109531319467686009567432944533210925482024146045378389248969137797688527158363574646639 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800) * (17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 : Int) = (12074444586490900394724095774870092028274154171266187839374560562800941815844742327109748978024088627017783686580178885284209341972269005287373717833022178138039786375905471373 : Int) * 942423923478465260460055448459450242754306994881055317920670477132054454851773952064606850616614768392594957528582770680168222036356164585088507581944138878156800 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) + ((q11EdgeS003G009082P06LogUp - q11EdgeS003G009082P06LogDown) / q11EdgeS003G009082P06LogDown)) + ((q11EdgeS003G009082P06LogK : Rat) * L2.hi)) = N3.frac (12074444586490900394724095774870092028274154171266187839374560562800941815844742327109748978024088627017783686580178885284209341972269005287373717833022178138039786375905471373) (17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (738568200208 : Int) * 17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 ≤ (12074444586474197929115023711237219981475302361995190791431297658982105289479678328376260159795912832973805010681853986338434264664643593731370712064460729561674382102263043187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753853349412983486730972242753699740590249289726260821548490749330830549118233122488912905363165507673538417279396194440030473486471104563701295637360161338239507865756762112 rfl
  have hInt115 : (12074444586474197929115023711237219981475302361995190791431297658982105289479678328376260159795912832973805010681853986338434264664643593731370712064460729561674382102263043187 : Int) * 1099511627776 < ((738568200208 : Int)+1) * 17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17221456470351444851511662501117040058037737520596602145383242899580730555690077425618364976576050503232584887632842321035590216599057547343046666969911774661760492134243237887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) + ((q11EdgeS003G009082P06LogK : Rat) * L2.lo))) = N3.frac (738568200208) 1099511627776 := root129_rdn_cert (738568200208 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((738568200210 : Int)-1) * 17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 < (12074444586490900394724095774870092028274154171266187839374560562800941815844742327109748978024088627017783686580178885284209341972269005287373717833022178138039786375905471373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143098679352039106354933736617362801318914569991106125182232814516327110183815507937782519800269165167763823947019287443865540603728309596669583110131720023132655231799656447 rfl
  have hInt119 : (12074444586490900394724095774870092028274154171266187839374560562800941815844742327109748978024088627017783686580178885284209341972269005287373717833022178138039786375905471373 : Int) * 1099511627776 ≤ (738568200210 : Int) * 17975309819764428338242634743870739798627986810322862966931733648911561104808310548107277881939216010906123304912238515475620690085528651906747962607271936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16832211140412389231887701007253376997309072240331756841749500834395233994624495040169495362138946845738359480965219228031755149481800342310078379497140215976867344768200343552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) + ((q11EdgeS003G009082P06LogUp - q11EdgeS003G009082P06LogDown) / q11EdgeS003G009082P06LogDown)) + ((q11EdgeS003G009082P06LogK : Rat) * L2.hi))) = N3.frac (738568200210) 1099511627776 := root129_rup_cert (738568200210 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082P06LogPositive.lo = N3.frac (46160512513) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G009082P06LogPositive.hi = N3.frac (369284100105) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (738568200208 : Int) * 68719476736 = (46160512513 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) + ((q11EdgeS003G009082P06LogK : Rat) * L2.lo))) = q11EdgeS003G009082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (738568200210 : Int) * 549755813888 = (369284100105 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082P06LogY * q11EdgeS003G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P06LogY) * q11EdgeS003G009082P06LogP6) / ((1 : Rat) - (q11EdgeS003G009082P06LogY ^ 2))))) + ((q11EdgeS003G009082P06LogUp - q11EdgeS003G009082P06LogDown) / q11EdgeS003G009082P06LogDown)) + ((q11EdgeS003G009082P06LogK : Rat) * L2.hi))) = q11EdgeS003G009082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082P06LogValue : QI := ⟨((46160512513 : Rat) / 68719476736), ((369284100105 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082P06LogValue_exact : logI q11EdgeS003G009082P06LogArgument = q11EdgeS003G009082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P06LogArgument q11EdgeS003G009082P06LogK q11EdgeS003G009082P06LogPositive q11EdgeS003G009082P06LogValue q11EdgeS003G009082P06LogK_exact q11EdgeS003G009082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P06LogArgument = N3.frac (49987006069437094457105494724247370927058641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (49987006069437094457105494724247370927058641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49987006069437094457105494724247370927058640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P06LogPositive.lo = N3.frac (46160512513) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G009082P06LogPositive.hi = N3.frac (369284100105) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G009082P06LogValue.lo = N3.frac (46160512513) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G009082P06LogValue.hi = N3.frac (369284100105) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46160512513 : Int) * 68719476736 = (46160512513 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G009082P06LogPositive.lo = q11EdgeS003G009082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369284100105 : Int) * 549755813888 = (369284100105 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G009082P06LogPositive.hi = q11EdgeS003G009082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P06AtanMagnitude : Rat := ((6970821518778139682121 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082P06AtanReduced : Rat := ((1180954454150000000000 : Rat) / 6970821518778139682121)
def q11EdgeS003G009082P06AtanRatio : Rat := ((-2247003702178139682121 : Rat) / 29064240529262558728484)
def q11EdgeS003G009082P06AtanDown : Rat := ((-21251258017 : Rat) / 274877906944)
def q11EdgeS003G009082P06AtanUp : Rat := ((-85005032067 : Rat) / 1099511627776)
def q11EdgeS003G009082P06AtanIndex : Nat := 1
theorem q11EdgeS003G009082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P06AtanArgument = q11EdgeS003G009082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P06AtanArgument = N3.frac (6970821518778139682121) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (6970821518778139682121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6970821518778139682121 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P06AtanMagnitude = N3.frac (6970821518778139682121) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6970821518778139682121 : Int) * 1180954454150000000000 = (6970821518778139682121 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082P06AtanArgument = q11EdgeS003G009082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P06AtanMagnitude = q11EdgeS003G009082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P06AtanMagnitude = N3.frac (6970821518778139682121) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (6970821518778139682121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5789867064628139682120 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (6970821518778139682121 : Int) = (1180954454150000000000 : Int) * 1 * (6970821518778139682121 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P06AtanMagnitude) = N3.frac (1180954454150000000000) (6970821518778139682121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P06AtanReduced = N3.frac (1180954454150000000000) (6970821518778139682121) := rfl
  have hInt14 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 6970821518778139682121 = (1180954454150000000000 : Int) * 6970821518778139682121 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P06AtanMagnitude) = q11EdgeS003G009082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P06AtanIndex_exact : atIdx q11EdgeS003G009082P06AtanReduced = q11EdgeS003G009082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P06AtanReduced = N3.frac (1180954454150000000000) (6970821518778139682121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6970821518778139682121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6970821518778139682120 rfl
  have hInt12 : (1 : Int) * 6970821518778139682121 ≤ (1180954454150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2476814114421860317879 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G009082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6970821518778139682121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6970821518778139682120 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1180954454150000000000 : Int) * 8 < (3 : Int) * 6970821518778139682121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11464828923134419046362 rfl
  have hBridge25 : q11EdgeS003G009082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G009082P06AtanIndex]
theorem q11EdgeS003G009082P06AtanRatio_exact : (q11EdgeS003G009082P06AtanReduced - (q11EdgeS003G009082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P06AtanReduced * ((q11EdgeS003G009082P06AtanIndex : Rat) / 4)) = q11EdgeS003G009082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P06AtanReduced = N3.frac (1180954454150000000000) (6970821518778139682121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G009082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G009082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27883286075112558728484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 4 - (1 : Int) * 6970821518778139682121) * (27883286075112558728484 : Int) = (-2247003702178139682121 : Int) * 6970821518778139682121 * 4 := rfl
  have hBridge16 : (q11EdgeS003G009082P06AtanReduced - ((q11EdgeS003G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2247003702178139682121) (27883286075112558728484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (1 : Int) * (6970821518778139682121 : Int) = (295238613537500000000 : Int) * 6970821518778139682121 * 4 := rfl
  have hBridge22 : (q11EdgeS003G009082P06AtanReduced * ((q11EdgeS003G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (295238613537500000000) (6970821518778139682121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6970821518778139682121 + (295238613537500000000 : Int) * 1) * (6970821518778139682121 : Int) = (7266060132315639682121 : Int) * 1 * 6970821518778139682121 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P06AtanReduced * ((q11EdgeS003G009082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7266060132315639682121) (6970821518778139682121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27883286075112558728484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6970821518778139682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29064240529262558728484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7266060132315639682121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2247003702178139682121 : Int) * 6970821518778139682121 * (29064240529262558728484 : Int) = (-2247003702178139682121 : Int) * 27883286075112558728484 * (7266060132315639682121 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P06AtanReduced - ((q11EdgeS003G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P06AtanReduced * ((q11EdgeS003G009082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2247003702178139682121) (29064240529262558728484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P06AtanRatio = N3.frac (-2247003702178139682121) (29064240529262558728484) := rfl
  have hInt35 : (29064240529262558728484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29064240529262558728484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2247003702178139682121 : Int) * 29064240529262558728484 = (-2247003702178139682121 : Int) * 29064240529262558728484 := rfl
  have hBridge38 : ((q11EdgeS003G009082P06AtanReduced - ((q11EdgeS003G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P06AtanReduced * ((q11EdgeS003G009082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P06AtanDown_exact : rdn q11EdgeS003G009082P06AtanRatio = q11EdgeS003G009082P06AtanDown := by
  have hBridge1 : q11EdgeS003G009082P06AtanRatio = N3.frac (-2247003702178139682121) (29064240529262558728484) := rfl
  have hInt2 : 0 < (29064240529262558728484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-85005032068 : Int) * 29064240529262558728484 ≤ (-2247003702178139682121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21444418494155810832016 rfl
  have hInt4 : (-2247003702178139682121 : Int) * 1099511627776 < ((-85005032068 : Int)+1) * 29064240529262558728484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7619822035106747896467 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P06AtanRatio) = N3.frac (-85005032068) 1099511627776 := root129_rdn_cert (-85005032068 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85005032068 : Int) * 274877906944 = (-21251258017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P06AtanRatio) = q11EdgeS003G009082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P06AtanUp_exact : rup q11EdgeS003G009082P06AtanRatio = q11EdgeS003G009082P06AtanUp := by
  have hBridge1 : q11EdgeS003G009082P06AtanRatio = N3.frac (-2247003702178139682121) (29064240529262558728484) := rfl
  have hInt2 : 0 < (29064240529262558728484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-85005032067 : Int)-1) * 29064240529262558728484 < (-2247003702178139682121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21444418494155810832015 rfl
  have hInt4 : (-2247003702178139682121 : Int) * 1099511627776 ≤ (-85005032067 : Int) * 29064240529262558728484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7619822035106747896468 rfl
  have hBridge5 : (rup q11EdgeS003G009082P06AtanRatio) = N3.frac (-85005032067) 1099511627776 := root129_rup_cert (-85005032067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P06AtanUp = N3.frac (-85005032067) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85005032067 : Int) * 1099511627776 = (-85005032067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P06AtanRatio) = q11EdgeS003G009082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P06AtanH0 : Rat := ((774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703 : Rat) / (315 * 2 ^ 380))
def q11EdgeS003G009082P06AtanH1 : Rat := ((3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833 : Rat) / (315 * 2 ^ 304))
def q11EdgeS003G009082P06AtanH2 : Rat := ((27060140759651862189745658090623672779609167815966813088718317383003823 : Rat) / (315 * 2 ^ 228))
def q11EdgeS003G009082P06AtanH3 : Rat := ((51143223090676067558271680139376936893669283229 : Rat) / (63 * 2 ^ 152))
def q11EdgeS003G009082P06AtanH4 : Rat := ((75188359752664690605445 : Rat) / (9 * 2 ^ 76))
def q11EdgeS003G009082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P06AtanP1 : Rat := ((451615967305106772289 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G009082P06AtanP2 : Rat := ((203956981924927269104181219422611698299521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G009082P06AtanP3 : Rat := ((92110229680656206482074498340238008125215563542546522264773569 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G009082P06AtanP4 : Rat := ((41598450475925108757617205113187352775051990203840170039907297331803360883028829441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G009082P06AtanP5 : Rat := ((18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G009082P06AtanP6 : Rat := ((8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G009082P06AtanH6_exact : hsum (-q11EdgeS003G009082P06AtanDown ^ 2) 6 0 = q11EdgeS003G009082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge8 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (-451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P06AtanH5_exact : hsum (-q11EdgeS003G009082P06AtanDown ^ 2) 5 1 = q11EdgeS003G009082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge8 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (-451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-451615967305106772289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH6)) = q11EdgeS003G009082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P06AtanDown ^ 2) 5 0 q11EdgeS003G009082P06AtanH6 q11EdgeS003G009082P06AtanH5 q11EdgeS003G009082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a194810e590ea0f9 : q11EdgeS003G009082P06AtanH4 = N3.frac (75188359752664690605445) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanH4_exact : hsum (-q11EdgeS003G009082P06AtanDown ^ 2) 4 2 = q11EdgeS003G009082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge8 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (-451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P06AtanH4 = N3.frac (75188359752664690605445) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a194810e590ea0f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-451615967305106772289 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-41055997027736979299 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH5) = N3.frac (-41055997027736979299) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-41055997027736979299 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75188359752664690605445 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH5)) = N3.frac (75188359752664690605445) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75188359752664690605445 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75188359752664690605445 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH5)) = q11EdgeS003G009082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P06AtanDown ^ 2) 4 1 q11EdgeS003G009082P06AtanH5 q11EdgeS003G009082P06AtanH4 q11EdgeS003G009082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7d61f36ab7ea88f : q11EdgeS003G009082P06AtanH3 = N3.frac (51143223090676067558271680139376936893669283229) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanH3_exact : hsum (-q11EdgeS003G009082P06AtanDown ^ 2) 3 3 = q11EdgeS003G009082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge8 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (-451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P06AtanH3 = N3.frac (51143223090676067558271680139376936893669283229) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c7d61f36ab7ea88f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P06AtanH4 = N3.frac (75188359752664690605445) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a194810e590ea0f9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-451615967305106772289 : Int) * (75188359752664690605445 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-33956263819784022832373537257841145158513605 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH4) = N3.frac (-33956263819784022832373537257841145158513605) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-33956263819784022832373537257841145158513605 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51143223090676067558271680139376936893669283229 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH4)) = N3.frac (51143223090676067558271680139376936893669283229) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51143223090676067558271680139376936893669283229 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51143223090676067558271680139376936893669283229 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH4)) = q11EdgeS003G009082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P06AtanDown ^ 2) 3 2 q11EdgeS003G009082P06AtanH4 q11EdgeS003G009082P06AtanH3 q11EdgeS003G009082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb68fa7bb951642c : q11EdgeS003G009082P06AtanH2 = N3.frac (27060140759651862189745658090623672779609167815966813088718317383003823) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanH2_exact : hsum (-q11EdgeS003G009082P06AtanDown ^ 2) 2 4 = q11EdgeS003G009082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge8 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (-451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P06AtanH2 = N3.frac (27060140759651862189745658090623672779609167815966813088718317383003823) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fb68fa7bb951642c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P06AtanH3 = N3.frac (51143223090676067558271680139376936893669283229) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c7d61f36ab7ea88f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-451615967305106772289 : Int) * (51143223090676067558271680139376936893669283229 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-23097096167196544655738623418422987883414752390816794446824349641181 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH3) = N3.frac (-23097096167196544655738623418422987883414752390816794446824349641181) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-23097096167196544655738623418422987883414752390816794446824349641181 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27060140759651862189745658090623672779609167815966813088718317383003823 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH3)) = N3.frac (27060140759651862189745658090623672779609167815966813088718317383003823) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27060140759651862189745658090623672779609167815966813088718317383003823 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27060140759651862189745658090623672779609167815966813088718317383003823 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH3)) = q11EdgeS003G009082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P06AtanDown ^ 2) 2 3 q11EdgeS003G009082P06AtanH3 q11EdgeS003G009082P06AtanH2 q11EdgeS003G009082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6db39be617b3503d : q11EdgeS003G009082P06AtanH1 = N3.frac (3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanH1_exact : hsum (-q11EdgeS003G009082P06AtanDown ^ 2) 1 5 = q11EdgeS003G009082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge8 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (-451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P06AtanH1 = N3.frac (3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6db39be617b3503d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P06AtanH2 = N3.frac (27060140759651862189745658090623672779609167815966813088718317383003823) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fb68fa7bb951642c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-451615967305106772289 : Int) * (27060140759651862189745658090623672779609167815966813088718317383003823 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-12220791644582522531036111058689921029337139662034192380212753594978785305481218822877460847 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH2) = N3.frac (-12220791644582522531036111058689921029337139662034192380212753594978785305481218822877460847) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-12220791644582522531036111058689921029337139662034192380212753594978785305481218822877460847 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH2)) = N3.frac (3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH2)) = q11EdgeS003G009082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P06AtanDown ^ 2) 1 4 q11EdgeS003G009082P06AtanH2 q11EdgeS003G009082P06AtanH1 q11EdgeS003G009082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_36fc2650e66def5a : q11EdgeS003G009082P06AtanH0 = N3.frac (774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanH0_exact : hsum (-q11EdgeS003G009082P06AtanDown ^ 2) 0 6 = q11EdgeS003G009082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge8 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (-451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P06AtanH0 = N3.frac (774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_36fc2650e66def5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P06AtanH1 = N3.frac (3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6db39be617b3503d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-451615967305106772289 : Int) * (3409999648597354102399952645469065389537129761696738708688503201320381798296924447565230130833 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-1540010289811368252886934571106562474687555821132308345983341366512654954724569740980632256546003600512945808886737 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH1) = N3.frac (-1540010289811368252886934571106562474687555821132308345983341366512654954724569740980632256546003600512945808886737) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-1540010289811368252886934571106562474687555821132308345983341366512654954724569740980632256546003600512945808886737 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH1)) = N3.frac (774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P06AtanDown ^ 2)) * q11EdgeS003G009082P06AtanH1)) = q11EdgeS003G009082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P06AtanDown ^ 2) 0 5 q11EdgeS003G009082P06AtanH1 q11EdgeS003G009082P06AtanH0 q11EdgeS003G009082P06AtanH1_exact hBridge33
theorem q11EdgeS003G009082P06AtanP0_exact : (q11EdgeS003G009082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b8b0e08682f8ea76 : q11EdgeS003G009082P06AtanP1 = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanP1_exact : (q11EdgeS003G009082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P06AtanP1 = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b8b0e08682f8ea76
  have hBridge2 : q11EdgeS003G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge10 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (451615967305106772289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P06AtanP0 * (q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (451615967305106772289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (451615967305106772289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P06AtanP0 * (q11EdgeS003G009082P06AtanDown ^ 2)) = q11EdgeS003G009082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06AtanDown ^ 2) 0 q11EdgeS003G009082P06AtanP0 q11EdgeS003G009082P06AtanP1 q11EdgeS003G009082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f68c76977f1b4ed4 : q11EdgeS003G009082P06AtanP2 = N3.frac (203956981924927269104181219422611698299521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanP2_exact : (q11EdgeS003G009082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P06AtanP2 = N3.frac (203956981924927269104181219422611698299521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f68c76977f1b4ed4
  have hBridge2 : q11EdgeS003G009082P06AtanP1 = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b8b0e08682f8ea76
  have hBridge3 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge10 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (451615967305106772289 : Int) * (451615967305106772289 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (203956981924927269104181219422611698299521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P06AtanP1 * (q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (203956981924927269104181219422611698299521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203956981924927269104181219422611698299521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (203956981924927269104181219422611698299521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P06AtanP1 * (q11EdgeS003G009082P06AtanDown ^ 2)) = q11EdgeS003G009082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06AtanDown ^ 2) 1 q11EdgeS003G009082P06AtanP1 q11EdgeS003G009082P06AtanP2 q11EdgeS003G009082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40a796a050f82912 : q11EdgeS003G009082P06AtanP3 = N3.frac (92110229680656206482074498340238008125215563542546522264773569) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanP3_exact : (q11EdgeS003G009082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P06AtanP3 = N3.frac (92110229680656206482074498340238008125215563542546522264773569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40a796a050f82912
  have hBridge2 : q11EdgeS003G009082P06AtanP2 = N3.frac (203956981924927269104181219422611698299521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f68c76977f1b4ed4
  have hBridge3 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge10 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203956981924927269104181219422611698299521 : Int) * (451615967305106772289 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (92110229680656206482074498340238008125215563542546522264773569 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P06AtanP2 * (q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (92110229680656206482074498340238008125215563542546522264773569) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92110229680656206482074498340238008125215563542546522264773569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (92110229680656206482074498340238008125215563542546522264773569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P06AtanP2 * (q11EdgeS003G009082P06AtanDown ^ 2)) = q11EdgeS003G009082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06AtanDown ^ 2) 2 q11EdgeS003G009082P06AtanP2 q11EdgeS003G009082P06AtanP3 q11EdgeS003G009082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7291773a53a7df17 : q11EdgeS003G009082P06AtanP4 = N3.frac (41598450475925108757617205113187352775051990203840170039907297331803360883028829441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanP4_exact : (q11EdgeS003G009082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P06AtanP4 = N3.frac (41598450475925108757617205113187352775051990203840170039907297331803360883028829441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7291773a53a7df17
  have hBridge2 : q11EdgeS003G009082P06AtanP3 = N3.frac (92110229680656206482074498340238008125215563542546522264773569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_40a796a050f82912
  have hBridge3 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge10 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92110229680656206482074498340238008125215563542546522264773569 : Int) * (451615967305106772289 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (41598450475925108757617205113187352775051990203840170039907297331803360883028829441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P06AtanP3 * (q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (41598450475925108757617205113187352775051990203840170039907297331803360883028829441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41598450475925108757617205113187352775051990203840170039907297331803360883028829441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (41598450475925108757617205113187352775051990203840170039907297331803360883028829441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P06AtanP3 * (q11EdgeS003G009082P06AtanDown ^ 2)) = q11EdgeS003G009082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06AtanDown ^ 2) 3 q11EdgeS003G009082P06AtanP3 q11EdgeS003G009082P06AtanP4 q11EdgeS003G009082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ae6e45d8e1854afc : q11EdgeS003G009082P06AtanP5 = N3.frac (18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanP5_exact : (q11EdgeS003G009082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P06AtanP5 = N3.frac (18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ae6e45d8e1854afc
  have hBridge2 : q11EdgeS003G009082P06AtanP4 = N3.frac (41598450475925108757617205113187352775051990203840170039907297331803360883028829441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7291773a53a7df17
  have hBridge3 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge10 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41598450475925108757617205113187352775051990203840170039907297331803360883028829441 : Int) * (451615967305106772289 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P06AtanP4 * (q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P06AtanP4 * (q11EdgeS003G009082P06AtanDown ^ 2)) = q11EdgeS003G009082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06AtanDown ^ 2) 4 q11EdgeS003G009082P06AtanP4 q11EdgeS003G009082P06AtanP5 q11EdgeS003G009082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e3df47ed6f99780c : q11EdgeS003G009082P06AtanP6 = N3.frac (8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanP6_exact : (q11EdgeS003G009082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P06AtanP6 = N3.frac (8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e3df47ed6f99780c
  have hBridge2 : q11EdgeS003G009082P06AtanP5 = N3.frac (18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ae6e45d8e1854afc
  have hBridge3 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21251258017 : Int) * (-21251258017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (451615967305106772289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P06AtanDown ^ 2) = (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanDown) := pow_two q11EdgeS003G009082P06AtanDown
  have hBridge10 : (q11EdgeS003G009082P06AtanDown ^ 2) = N3.frac (451615967305106772289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18786524450078497168084788537357323070373098145314305321276484128575930488722984003538451475877406160449 : Int) * (451615967305106772289 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P06AtanP5 * (q11EdgeS003G009082P06AtanDown ^ 2)) = N3.frac (8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P06AtanP5 * (q11EdgeS003G009082P06AtanDown ^ 2)) = q11EdgeS003G009082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P06AtanDown ^ 2) 5 q11EdgeS003G009082P06AtanP5 q11EdgeS003G009082P06AtanP6 q11EdgeS003G009082P06AtanP5_exact hBridge19
def q11EdgeS003G009082P06AtanSeries : QI := ⟨((-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523 : Rat) / (4095 * 2 ^ 494)), ((-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS003G009082P06AtanShifted : QI := ⟨((3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381 : Rat) / (390529632568359375 * 2 ^ 494)), ((3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS003G009082P06AtanPositive : QI := ⟨((28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813 : Rat) / (390529632568359375 * 2 ^ 494)), ((28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS003G009082P06AtanValue : QI := ⟨((771294106765 : Rat) / 549755813888), ((385647053383 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f3822d2fb854dfb3 : q11EdgeS003G009082P06AtanSeries.lo = N3.frac (-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d56dcf47fcddf753 : q11EdgeS003G009082P06AtanSeries.hi = N3.frac (-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanSeries_exact : atser q11EdgeS003G009082P06AtanRatio = q11EdgeS003G009082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P06AtanRatio q11EdgeS003G009082P06AtanDown q11EdgeS003G009082P06AtanUp q11EdgeS003G009082P06AtanH0 q11EdgeS003G009082P06AtanP6 q11EdgeS003G009082P06AtanSeries
    q11EdgeS003G009082P06AtanDown_exact q11EdgeS003G009082P06AtanUp_exact q11EdgeS003G009082P06AtanH0_exact q11EdgeS003G009082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P06AtanDown = N3.frac (-21251258017) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G009082P06AtanUp = N3.frac (-85005032067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082P06AtanH0 = N3.frac (774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_36fc2650e66def5a
  have hBridge7 : q11EdgeS003G009082P06AtanP6 = N3.frac (8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e3df47ed6f99780c
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21251258017 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21251258016 rfl
  have hBridge11 : q11EdgeS003G009082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-21251258017 : Int) * (774186986701704941238856667400470834312819811066156172929248685029574992421626764171237734636500773077867542750278703 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (-16452447407801679520070766665008158367264990695796076687336734491521463439802810016275784269006855634697730383135950516113111951 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanH0) = N3.frac (-16452447407801679520070766665008158367264990695796076687336734491521463439802810016275784269006855634697730383135950516113111951) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G009082P06AtanDown) = N3.frac (21251258017) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21251258017) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21251258017 : Int) * (8484294411823239561963204296927320017470153909540957694695385040079896410417352037352645147729147841309136027059078840997761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (180301929637846919328082113574085557987587188328356169999253139705899764912411274799701683651835202407199020770382778152388736730299937 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G009082P06AtanDown) * q11EdgeS003G009082P06AtanP6) = N3.frac (180301929637846919328082113574085557987587188328356169999253139705899764912411274799701683651835202407199020770382778152388736730299937) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (180301929637846919328082113574085557987587188328356169999253139705899764912411274799701683651835202407199020770382778152388736730299937 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (180301929637846919328082113574085557987587188328356169999253139705899764912411274799701683651835202407199020770382778152388736730299937 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G009082P06AtanDown) * q11EdgeS003G009082P06AtanP6) / (13 : Rat)) = N3.frac (180301929637846919328082113574085557987587188328356169999253139705899764912411274799701683651835202407199020770382778152388736730299937) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-16452447407801679520070766665008158367264990695796076687336734491521463439802810016275784269006855634697730383135950516113111951 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (180301929637846919328082113574085557987587188328356169999253139705899764912411274799701683651835202407199020770382778152388736730299937 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanH0) - (((-q11EdgeS003G009082P06AtanDown) * q11EdgeS003G009082P06AtanP6) / (13 : Rat))) = N3.frac (-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-16452447407801679520070766665008158367264990695796076687336734491521463439802810016275784269006855634697730383135950516113111951 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (180301929637846919328082113574085557987587188328356169999253139705899764912411274799701683651835202407199020770382778152388736730299937 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-16160453129553814797511093021245408023065375293221821331173485454942309353407260671752994232625106440219220610342593457634073548803711381662402983546213 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanH0) + (((-q11EdgeS003G009082P06AtanDown) * q11EdgeS003G009082P06AtanP6) / (13 : Rat))) = N3.frac (-16160453129553814797511093021245408023065375293221821331173485454942309353407260671752994232625106440219220610342593457634073548803711381662402983546213) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-85005032067 : Int) * 274877906944 - (-21251258017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G009082P06AtanUp - q11EdgeS003G009082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-16160453129553814797511093021245408023065375293221821331173485454942309353407260671752994232625106440219220610342593457634073548803711381662402983546213 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanH0) + (((-q11EdgeS003G009082P06AtanDown) * q11EdgeS003G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P06AtanUp - q11EdgeS003G009082P06AtanDown)) = N3.frac (-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G009082P06AtanSeries.lo = N3.frac (-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3822d2fb854dfb3
  have hBridge53 : q11EdgeS003G009082P06AtanSeries.hi = N3.frac (-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d56dcf47fcddf753
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanH0) - (((-q11EdgeS003G009082P06AtanDown) * q11EdgeS003G009082P06AtanP6) / (13 : Rat))) = q11EdgeS003G009082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G009082P06AtanDown * q11EdgeS003G009082P06AtanH0) + (((-q11EdgeS003G009082P06AtanDown) * q11EdgeS003G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P06AtanUp - q11EdgeS003G009082P06AtanDown)) = q11EdgeS003G009082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1ecb0794ee5490ae : q11EdgeS003G009082P06AtanShifted.lo = N3.frac (3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6072671718c399d8 : q11EdgeS003G009082P06AtanShifted.hi = N3.frac (3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanShifted_exact : atanS q11EdgeS003G009082P06AtanReduced = q11EdgeS003G009082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P06AtanReduced q11EdgeS003G009082P06AtanRatio q11EdgeS003G009082P06AtanIndex q11EdgeS003G009082P06AtanSeries q11EdgeS003G009082P06AtanShifted
    q11EdgeS003G009082P06AtanIndex_exact q11EdgeS003G009082P06AtanRatio_exact q11EdgeS003G009082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G009082P06AtanSeries.lo = N3.frac (-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3822d2fb854dfb3
  have hBridge9 : q11EdgeS003G009082P06AtanSeries.hi = N3.frac (-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d56dcf47fcddf753
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-16160453129553928387726764864804584714796926967123353511102132319329408882885275388604889051728230252279921266520109993017158889953947386566543072506523 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G009082P06AtanSeries.lo) = N3.frac (3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-16160453129363324904647700367370241239494087064858419003364553137703736402005998727124234904879778289648157455080428815971503308890890633267575654501733 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G009082P06AtanSeries.hi) = N3.frac (3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G009082P06AtanShifted.lo = N3.frac (3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ecb0794ee5490ae
  have hBridge21 : q11EdgeS003G009082P06AtanShifted.hi = N3.frac (3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6072671718c399d8
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G009082P06AtanSeries.lo) = q11EdgeS003G009082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G009082P06AtanSeries.hi) = q11EdgeS003G009082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G009082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2b22aa907368cdf3 : q11EdgeS003G009082P06AtanPositive.lo = N3.frac (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a36b8ff07a15651e : q11EdgeS003G009082P06AtanPositive.hi = N3.frac (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P06AtanPositive_exact : atanP q11EdgeS003G009082P06AtanMagnitude = q11EdgeS003G009082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P06AtanMagnitude q11EdgeS003G009082P06AtanReduced q11EdgeS003G009082P06AtanShifted q11EdgeS003G009082P06AtanPositive
    q11EdgeS003G009082P06AtanReduced_exact q11EdgeS003G009082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P06AtanMagnitude = N3.frac (6970821518778139682121) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (6970821518778139682121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5789867064628139682120 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P06AtanShifted.lo = N3.frac (3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ecb0794ee5490ae
  have hBridge24 : q11EdgeS003G009082P06AtanShifted.hi = N3.frac (3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6072671718c399d8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3352099584050235290310622913776938841219538080480713258197743164588741617897710003103250780079959678472134627591121144478834432137619389283572794402759412032664781227 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P06AtanShifted.hi) = N3.frac (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3352099584032057925627666580445968756053456626081524135354210355001716363823759559478591597664272817474268733171736023642952425356756060718363578399017549602827255381 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P06AtanShifted.lo) = N3.frac (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P06AtanPositive.lo = N3.frac (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2b22aa907368cdf3
  have hBridge46 : q11EdgeS003G009082P06AtanPositive.hi = N3.frac (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a36b8ff07a15651e
  have hInt47 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P06AtanShifted.hi) = q11EdgeS003G009082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P06AtanShifted.lo) = q11EdgeS003G009082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P06AtanValue_exact : atanI q11EdgeS003G009082P06AtanArgument = q11EdgeS003G009082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P06AtanArgument q11EdgeS003G009082P06AtanMagnitude q11EdgeS003G009082P06AtanPositive q11EdgeS003G009082P06AtanValue
    q11EdgeS003G009082P06AtanMagnitude_exact q11EdgeS003G009082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P06AtanArgument = N3.frac (6970821518778139682121) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (6970821518778139682121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6970821518778139682121 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P06AtanPositive.lo = N3.frac (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2b22aa907368cdf3
  have hBridge10 : q11EdgeS003G009082P06AtanPositive.hi = N3.frac (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a36b8ff07a15651e
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1542588213530 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11576518257008674418266209583739436718547992240670700296056312685431145243208075016948333721722647935744136946273645181613199205596700460585355403210695045743418277888 rfl
  have hInt13 : (28023477890755879646069558382345945986266186951084723405602981805991241749513813583690949417730364198600574664579356167796430610562568466414058732645339282356154121813 : Int) * 1099511627776 < ((1542588213530 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8397794732903807124714478941265275815890303687787201052019074423421819241896519068040187359597663973473818183323480007069393701288745677429110644789304954256581722111 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P06AtanPositive.lo) = N3.frac (1542588213530) 1099511627776 := root129_rdn_cert (1542588213530 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1542588213532 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11588429208141432046178753798365560149273524648435190242125422776603376730691067569359338793269063763725409508752959935774435172522202273071736630216503265247178522623 rfl
  have hInt17 : (28023477890774057010852386280626478479147171848108936091118706095220556510328140962859873422571574030023383164405342848178402392991417420922680913183508375476063977899 : Int) * 1099511627776 ≤ (1542588213532 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8385883781771049496801934726639152385164771280022711105949964332249587754413526515629182288051248145492545620844165252908157734363243864942729417783496734752821477376 rfl
  have hBridge18 : (rup q11EdgeS003G009082P06AtanPositive.hi) = N3.frac (1542588213532) 1099511627776 := root129_rup_cert (1542588213532 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P06AtanValue.lo = N3.frac (771294106765) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G009082P06AtanValue.hi = N3.frac (385647053383) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1542588213530 : Int) * 549755813888 = (771294106765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P06AtanPositive.lo) = q11EdgeS003G009082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1542588213532 : Int) * 274877906944 = (385647053383 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P06AtanPositive.hi) = q11EdgeS003G009082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P06 : EV := ⟨⟨((-323415477269 : Rat) / 549755813888), ((-646830954535 : Rat) / 1099511627776)⟩, ⟨((46160512513 : Rat) / 137438953472), ((369284100105 : Rat) / 1099511627776)⟩, ⟨((771294106765 : Rat) / 549755813888), ((385647053383 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G009082P06AtU_exact : edge q11EdgeS003G009082P06U q11EdgeS003G009082Y = q11EdgeS003G009082P06 := by
  refine q11Edge082_exact q11EdgeS003G009082P06U q11EdgeS003G009082Y q11EdgeS003G009082P06LogArgument q11EdgeS003G009082P06AtanArgument q11EdgeS003G009082P06LogValue q11EdgeS003G009082P06AtanValue q11EdgeS003G009082P06
    q11EdgeS003G009082P06LogArgument_exact q11EdgeS003G009082P06AtanArgument_exact q11EdgeS003G009082P06LogValue_exact q11EdgeS003G009082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P06U = N3.frac (6970821518778139682121) (5053189428987880645000) := rfl
  have hBridge5 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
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
  have hInt17 : 0 < (5053189428987880645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5053189428987880644999 rfl
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (6970821518778139682121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6970821518778139682121 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P06LogValue.lo = N3.frac (46160512513) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G009082P06LogValue.hi = N3.frac (369284100105) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (46160512513 : Int) * (137438953472 : Int) = (46160512513 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.lo) = N3.frac (46160512513) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (369284100105 : Int) * (1099511627776 : Int) = (369284100105 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.hi) = N3.frac (369284100105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P06AtanValue.lo = N3.frac (771294106765) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G009082P06AtanValue.hi = N3.frac (385647053383) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((46160512513 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-91278440959 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.lo) - (1 : Rat)) = N3.frac (-91278440959) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6970821518778139682121 : Int) * (-91278440959 : Int) * (694505066815867576020044349440000 : Int) = (-636285720437517132794336726394039 : Int) * 5053189428987880645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636285720437517132794336726394039) (694505066815867576020044349440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (771294106765 : Int) * (4340656667599172350125277184 : Int) = (1423223766943394370819921875 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P06AtanValue.lo) = N3.frac (1423223766943394370819921875) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636285720437517132794336726394039 : Int) * 4340656667599172350125277184 + (1423223766943394370819921875 : Int) * 694505066815867576020044349440000) * (694505066815867576020044349440000 : Int) = (-408569917726574033463149226394039 : Int) * 694505066815867576020044349440000 * 4340656667599172350125277184 := rfl
  have hBridge57 : ((q11EdgeS003G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P06AtanValue.lo)) = N3.frac (-408569917726574033463149226394039) (694505066815867576020044349440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((369284100105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-730227527671 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.hi) - (1 : Rat)) = N3.frac (-730227527671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6970821518778139682121 : Int) * (-730227527671 : Int) * (5556040534526940608160354795520000 : Int) = (-5090285763493166240835915671470191 : Int) * 5053189428987880645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.hi) - (1 : Rat))) = N3.frac (-5090285763493166240835915671470191) (5556040534526940608160354795520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (385647053383 : Int) * (2170328333799586175062638592 : Int) = (711611883472619806077265625 : Int) * 1010637885797576129 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P06AtanValue.hi) = N3.frac (711611883472619806077265625) (2170328333799586175062638592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5090285763493166240835915671470191 : Int) * 2170328333799586175062638592 + (711611883472619806077265625 : Int) * 5556040534526940608160354795520000) * (5556040534526940608160354795520000 : Int) = (-3268559341803259537278115671470191 : Int) * 5556040534526940608160354795520000 * 2170328333799586175062638592 := rfl
  have hBridge77 : ((q11EdgeS003G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P06AtanValue.hi)) = N3.frac (-3268559341803259537278115671470191) (5556040534526940608160354795520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (694505066815867576020044349440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-646830954538 : Int) * 694505066815867576020044349440000 ≤ (-408569917726574033463149226394039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133279656808465145663462085492736 rfl
  have hInt80 : (-408569917726574033463149226394039 : Int) * 1099511627776 < ((-646830954538 : Int)+1) * 694505066815867576020044349440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561225410007402430356582263947263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P06AtanValue.lo))) = N3.frac (-646830954538) 1099511627776 := root129_rdn_cert (-646830954538 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5556040534526940608160354795520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-646830954535 : Int)-1) * 5556040534526940608160354795520000 < (-3268559341803259537278115671470191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215601808885128978421747007094783 rfl
  have hInt84 : (-3268559341803259537278115671470191 : Int) * 1099511627776 ≤ (-646830954535 : Int) * 5556040534526940608160354795520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5340438725641811629738607788425216 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P06AtanValue.hi))) = N3.frac (-646830954535) 1099511627776 := root129_rup_cert (-646830954535 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P06.g.lo = N3.frac (-323415477269) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-646830954538 : Int) * 549755813888 = (-323415477269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P06AtanValue.lo))) = q11EdgeS003G009082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P06.g.hi = N3.frac (-646830954535) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-646830954535 : Int) * 1099511627776 = (-646830954535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P06AtanValue.hi))) = q11EdgeS003G009082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P06.l.lo = N3.frac (46160512513) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46160512513 : Int) * 137438953472 = (46160512513 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.lo) = q11EdgeS003G009082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P06.l.hi = N3.frac (369284100105) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (369284100105 : Int) * 1099511627776 = (369284100105 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P06LogValue.hi) = q11EdgeS003G009082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P06.a.lo = N3.frac (771294106765) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (771294106765 : Int) * 549755813888 = (771294106765 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G009082P06AtanValue.lo = q11EdgeS003G009082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P06.a.hi = N3.frac (385647053383) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (385647053383 : Int) * 274877906944 = (385647053383 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G009082P06AtanValue.hi = q11EdgeS003G009082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P06_exact : edge (q11EdgeS003G009082X - pinnedEdge 6) q11EdgeS003G009082Y = q11EdgeS003G009082P06 := by
  rw [q11EdgeS003G009082P06U_exact]
  exact q11EdgeS003G009082P06AtU_exact

end Li2Lean.P0.Q11Data
end
