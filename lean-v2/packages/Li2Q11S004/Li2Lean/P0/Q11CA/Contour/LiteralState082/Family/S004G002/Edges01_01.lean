/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082P01U : Rat := ((199400011667497039943 : Rat) / 107121074509716222500)
def q11EdgeS004G002082P01LogArgument : Rat := ((43494727336638239900980577078666937443249 : Rat) / 11474924604116174638656557479669506250000)
def q11EdgeS004G002082P01AtanArgument : Rat := ((199400011667497039943 : Rat) / 61109432035000000000)
theorem q11EdgeS004G002082P01U_exact : q11EdgeS004G002082X - pinnedEdge 1 = q11EdgeS004G002082P01U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (12 : Int) * 214242149019432445000) * (107121074509716222500 : Int) = (199400011667497039943 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 1) = N3.frac (199400011667497039943) (107121074509716222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P01U = N3.frac (199400011667497039943) (107121074509716222500) := rfl
  have hInt9 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199400011667497039943 : Int) * 107121074509716222500 = (199400011667497039943 : Int) * 107121074509716222500 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 1) = q11EdgeS004G002082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P01LogArgument_exact : q11EdgeS004G002082P01U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P01LogArgument := by
  have hBridge1 : q11EdgeS004G002082P01U = N3.frac (199400011667497039943) (107121074509716222500) := rfl
  have hInt2 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199400011667497039943 : Int) * (199400011667497039943 : Int) * (11474924604116174638656557479669506250000 : Int) = (39760364652997955659755577078666937443249 : Int) * 107121074509716222500 * 107121074509716222500 := rfl
  have hBridge6 : (q11EdgeS004G002082P01U * q11EdgeS004G002082P01U) = N3.frac (39760364652997955659755577078666937443249) (11474924604116174638656557479669506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01U ^ 2) = (q11EdgeS004G002082P01U * q11EdgeS004G002082P01U) := pow_two q11EdgeS004G002082P01U
  have hBridge8 : (q11EdgeS004G002082P01U ^ 2) = N3.frac (39760364652997955659755577078666937443249) (11474924604116174638656557479669506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39760364652997955659755577078666937443249 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 11474924604116174638656557479669506250000) * (11474924604116174638656557479669506250000 : Int) = (43494727336638239900980577078666937443249 : Int) * 11474924604116174638656557479669506250000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P01U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (43494727336638239900980577078666937443249) (11474924604116174638656557479669506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P01LogArgument = N3.frac (43494727336638239900980577078666937443249) (11474924604116174638656557479669506250000) := rfl
  have hInt23 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43494727336638239900980577078666937443249 : Int) * 11474924604116174638656557479669506250000 = (43494727336638239900980577078666937443249 : Int) * 11474924604116174638656557479669506250000 := rfl
  have hBridge26 : ((q11EdgeS004G002082P01U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P01AtanArgument_exact : q11EdgeS004G002082P01U / q11EdgeS004G002082Y = q11EdgeS004G002082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P01U = N3.frac (199400011667497039943) (107121074509716222500) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199400011667497039943 : Int) * 42848429803886489 * (61109432035000000000 : Int) = (199400011667497039943 : Int) * 107121074509716222500 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P01U / q11EdgeS004G002082Y) = N3.frac (199400011667497039943) (61109432035000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P01AtanArgument = N3.frac (199400011667497039943) (61109432035000000000) := rfl
  have hInt10 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199400011667497039943 : Int) * 61109432035000000000 = (199400011667497039943 : Int) * 61109432035000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P01U / q11EdgeS004G002082Y) = q11EdgeS004G002082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P01LogK : Int := 2
def q11EdgeS004G002082P01LogDown : Rat := ((1041901365443 : Rat) / 1099511627776)
def q11EdgeS004G002082P01LogUp : Rat := ((260475341361 : Rat) / 274877906944)
def q11EdgeS004G002082P01LogY : Rat := ((-57610262333 : Rat) / 2141412993219)
theorem q11EdgeS004G002082P01LogK_exact : logRed q11EdgeS004G002082P01LogArgument = q11EdgeS004G002082P01LogK := by
  have hBridge1 : q11EdgeS004G002082P01LogArgument = N3.frac (43494727336638239900980577078666937443249) (11474924604116174638656557479669506250000) := rfl
  have hInt2 : (11474924604116174638656557479669506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (356800999267953480491281310324288869249 : Int) * 43494727336638239900980577078666937443249 + (-1352423890526730254266216786057297166851 : Int) * 11474924604116174638656557479669506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P01LogArgument.num = (43494727336638239900980577078666937443249 : Int) ∧ q11EdgeS004G002082P01LogArgument.den = (11474924604116174638656557479669506250000 : Nat) := N3.canonical hInt2 (356800999267953480491281310324288869249) (-1352423890526730254266216786057297166851) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 43494727336638239900980577078666937443249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (43494727336638239900980577078666937443249 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 43494727336638239900980577078666937443249 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 11474924604116174638656557479669506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (11474924604116174638656557479669506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 11474924604116174638656557479669506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22949849208232349277313114959339012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43494727336638239900980577078666937443249 : Int) * 1 * (22949849208232349277313114959339012500000 : Int) = (43494727336638239900980577078666937443249 : Int) * 11474924604116174638656557479669506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P01LogArgument / pow2z (1 : Int)) = N3.frac (43494727336638239900980577078666937443249) (22949849208232349277313114959339012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (22949849208232349277313114959339012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22949849208232349277313114959339012499999 rfl
  have hInt41 : (4 : Int) * 22949849208232349277313114959339012500000 < (43494727336638239900980577078666937443249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38684785176985322593689271398644762329746 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 43494727336638239900980577078666937443249 : Int) - (Nat.log2 11474924604116174638656557479669506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G002082P01LogArgument (1) he hBridge42
theorem q11EdgeS004G002082P01LogDown_exact : rdn (q11EdgeS004G002082P01LogArgument / pow2z q11EdgeS004G002082P01LogK) = q11EdgeS004G002082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogArgument = N3.frac (43494727336638239900980577078666937443249) (11474924604116174638656557479669506250000) := rfl
  have hInt10 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43494727336638239900980577078666937443249 : Int) * 1 * (45899698416464698554626229918678025000000 : Int) = (43494727336638239900980577078666937443249 : Int) * 11474924604116174638656557479669506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P01LogArgument / pow2z q11EdgeS004G002082P01LogK) = N3.frac (43494727336638239900980577078666937443249) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45899698416464698554626229918678025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041901365443 : Int) * 45899698416464698554626229918678025000000 ≤ (43494727336638239900980577078666937443249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43921980302289885551026095400981537084224 rfl
  have hInt18 : (43494727336638239900980577078666937443249 : Int) * 1099511627776 < ((1041901365443 : Int)+1) * 45899698416464698554626229918678025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1977718114174813003600134517696487915775 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P01LogArgument / pow2z q11EdgeS004G002082P01LogK)) = N3.frac (1041901365443) 1099511627776 := root129_rdn_cert (1041901365443 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P01LogDown = N3.frac (1041901365443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041901365443 : Int) * 1099511627776 = (1041901365443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P01LogArgument / pow2z q11EdgeS004G002082P01LogK)) = q11EdgeS004G002082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P01LogUp_exact : rup (q11EdgeS004G002082P01LogArgument / pow2z q11EdgeS004G002082P01LogK) = q11EdgeS004G002082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogArgument = N3.frac (43494727336638239900980577078666937443249) (11474924604116174638656557479669506250000) := rfl
  have hInt10 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43494727336638239900980577078666937443249 : Int) * 1 * (45899698416464698554626229918678025000000 : Int) = (43494727336638239900980577078666937443249 : Int) * 11474924604116174638656557479669506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P01LogArgument / pow2z q11EdgeS004G002082P01LogK) = N3.frac (43494727336638239900980577078666937443249) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45899698416464698554626229918678025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041901365444 : Int)-1) * 45899698416464698554626229918678025000000 < (43494727336638239900980577078666937443249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43921980302289885551026095400981537084223 rfl
  have hInt18 : (43494727336638239900980577078666937443249 : Int) * 1099511627776 ≤ (1041901365444 : Int) * 45899698416464698554626229918678025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1977718114174813003600134517696487915776 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P01LogArgument / pow2z q11EdgeS004G002082P01LogK)) = N3.frac (1041901365444) 1099511627776 := root129_rup_cert (1041901365444 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P01LogUp = N3.frac (260475341361) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041901365444 : Int) * 274877906944 = (260475341361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P01LogArgument / pow2z q11EdgeS004G002082P01LogK)) = q11EdgeS004G002082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P01LogY_exact : logCoordinate q11EdgeS004G002082P01LogDown = q11EdgeS004G002082P01LogY := by
  have hBridge1 : q11EdgeS004G002082P01LogDown = N3.frac (1041901365443) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1041901365443 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-57610262333 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P01LogDown - (1 : Rat)) = N3.frac (-57610262333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1041901365443 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2141412993219 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P01LogDown + (1 : Rat)) = N3.frac (2141412993219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57610262333 : Int) * 1099511627776 * (2141412993219 : Int) = (-57610262333 : Int) * 1099511627776 * (2141412993219 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P01LogDown - (1 : Rat)) / (q11EdgeS004G002082P01LogDown + (1 : Rat))) = N3.frac (-57610262333) (2141412993219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P01LogDown = ((q11EdgeS004G002082P01LogDown - (1 : Rat)) / (q11EdgeS004G002082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P01LogDown = N3.frac (-57610262333) (2141412993219) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt23 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57610262333 : Int) * 2141412993219 = (-57610262333 : Int) * 2141412993219 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P01LogDown = q11EdgeS004G002082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P01LogH0 : Rat := ((86761562295195416583369184655896150572735084670055786095701337398513277765815122357938575694768174710855643043395942457000588 : Rat) / 86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265)
def q11EdgeS004G002082P01LogH1 : Rat := ((6307962262778199439733961690182260544159486037210990026338825191054666900520544466723642362130589907 : Rat) / 18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865)
def q11EdgeS004G002082P01LogH2 : Rat := ((825420793134662292966760620291200109061631128970078497915039800290958889568 : Rat) / 4124970251818591553845787637460373671730552805297061672885147796998163952465)
def q11EdgeS004G002082P01LogH3 : Rat := ((25715588221647909981797350117138240966216231268335 : Rat) / 179907782096897285872373398558826056673084824025013)
def q11EdgeS004G002082P01LogH4 : Rat := ((623111310663375556138612 : Rat) / 5604682853644302926644619)
def q11EdgeS004G002082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P01LogP1 : Rat := ((3318942326077078602889 : Rat) / 4585649607527156939981961)
def q11EdgeS004G002082P01LogP2 : Rat := ((11015378163825929151120437070651320159146321 : Rat) / 21028182323013968478589098532849798831919005405521)
def q11EdgeS004G002082P01LogP3 : Rat := ((36559404825667088315092569695364779902348628337213085557604321369 : Rat) / 96427876016538503856135295421151592326168766877074168976535922527229806681)
def q11EdgeS004G002082P01LogP4 : Rat := ((121338556092093098440556537944807006312402586970509528660230193154749328914991487835041 : Rat) / 442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441)
def q11EdgeS004G002082P01LogP5 : Rat := ((402715669599125544726994784428562267711982564087618783733344250478045462921563594553209554975018399578033449 : Rat) / 2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801)
def q11EdgeS004G002082P01LogP6 : Rat := ((1336590081207009984156437832504868872543185421146586764569438091273330434993169646712769625213738681656635611266405939383030034161 : Rat) / 9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761)
theorem q11EdgeS004G002082P01LogH6_exact : hsum (q11EdgeS004G002082P01LogY ^ 2) 6 0 = q11EdgeS004G002082P01LogH6 := by
  have hBridge1 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt2 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge6 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge8 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P01LogH5_exact : hsum (q11EdgeS004G002082P01LogY ^ 2) 5 1 = q11EdgeS004G002082P01LogH5 := by
  have hBridge1 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt2 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge6 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge8 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3318942326077078602889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4585649607527156939981961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH6)) = q11EdgeS004G002082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 5 0 q11EdgeS004G002082P01LogH6 q11EdgeS004G002082P01LogH5 q11EdgeS004G002082P01LogH6_exact hBridge32
theorem q11EdgeS004G002082P01LogH4_exact : hsum (q11EdgeS004G002082P01LogY ^ 2) 4 2 = q11EdgeS004G002082P01LogH4 := by
  have hBridge1 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt2 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge6 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge8 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogH4 = N3.frac (623111310663375556138612) (5604682853644302926644619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50442145682798726339801571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3318942326077078602889 : Int) * (1 : Int) * (50442145682798726339801571 : Int) = (3318942326077078602889 : Int) * 4585649607527156939981961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH5) = N3.frac (3318942326077078602889) (50442145682798726339801571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50442145682798726339801571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5604682853644302926644619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50442145682798726339801571 + (3318942326077078602889 : Int) * 9) * (5604682853644302926644619 : Int) = (623111310663375556138612 : Int) * 9 * 50442145682798726339801571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH5)) = N3.frac (623111310663375556138612) (5604682853644302926644619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5604682853644302926644619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5604682853644302926644619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623111310663375556138612 : Int) * 5604682853644302926644619 = (623111310663375556138612 : Int) * 5604682853644302926644619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH5)) = q11EdgeS004G002082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 4 1 q11EdgeS004G002082P01LogH5 q11EdgeS004G002082P01LogH4 q11EdgeS004G002082P01LogH5_exact hBridge32
theorem q11EdgeS004G002082P01LogH3_exact : hsum (q11EdgeS004G002082P01LogY ^ 2) 3 3 = q11EdgeS004G002082P01LogH3 := by
  have hBridge1 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt2 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge6 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge8 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogH3 = N3.frac (25715588221647909981797350117138240966216231268335) (179907782096897285872373398558826056673084824025013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P01LogH4 = N3.frac (623111310663375556138612) (5604682853644302926644619) := rfl
  have hInt19 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5604682853644302926644619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25701111728128183696053342651260865239012117717859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3318942326077078602889 : Int) * (623111310663375556138612 : Int) * (25701111728128183696053342651260865239012117717859 : Int) = (2068070502818040820572495125339389600587650068 : Int) * 4585649607527156939981961 * 5604682853644302926644619 := rfl
  have hBridge23 : ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH4) = N3.frac (2068070502818040820572495125339389600587650068) (25701111728128183696053342651260865239012117717859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25701111728128183696053342651260865239012117717859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179907782096897285872373398558826056673084824025013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25701111728128183696053342651260865239012117717859 + (2068070502818040820572495125339389600587650068 : Int) * 7) * (179907782096897285872373398558826056673084824025013 : Int) = (25715588221647909981797350117138240966216231268335 : Int) * 7 * 25701111728128183696053342651260865239012117717859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH4)) = N3.frac (25715588221647909981797350117138240966216231268335) (179907782096897285872373398558826056673084824025013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179907782096897285872373398558826056673084824025013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179907782096897285872373398558826056673084824025013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25715588221647909981797350117138240966216231268335 : Int) * 179907782096897285872373398558826056673084824025013 = (25715588221647909981797350117138240966216231268335 : Int) * 179907782096897285872373398558826056673084824025013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH4)) = q11EdgeS004G002082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 3 2 q11EdgeS004G002082P01LogH4 q11EdgeS004G002082P01LogH3 q11EdgeS004G002082P01LogH4_exact hBridge32
theorem q11EdgeS004G002082P01LogH2_exact : hsum (q11EdgeS004G002082P01LogY ^ 2) 2 4 = q11EdgeS004G002082P01LogH2 := by
  have hBridge1 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt2 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge6 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge8 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogH2 = N3.frac (825420793134662292966760620291200109061631128970078497915039800290958889568) (4124970251818591553845787637460373671730552805297061672885147796998163952465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P01LogH3 = N3.frac (25715588221647909981797350117138240966216231268335) (179907782096897285872373398558826056673084824025013) := rfl
  have hInt19 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179907782096897285872373398558826056673084824025013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (824994050363718310769157527492074734346110561059412334577029559399632790493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3318942326077078602889 : Int) * (25715588221647909981797350117138240966216231268335 : Int) * (824994050363718310769157527492074734346110561059412334577029559399632790493 : Int) = (85348554188796439520618559825074943104113582133232667602048178265219815 : Int) * 4585649607527156939981961 * 179907782096897285872373398558826056673084824025013 := rfl
  have hBridge23 : ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH3) = N3.frac (85348554188796439520618559825074943104113582133232667602048178265219815) (824994050363718310769157527492074734346110561059412334577029559399632790493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (824994050363718310769157527492074734346110561059412334577029559399632790493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4124970251818591553845787637460373671730552805297061672885147796998163952465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 824994050363718310769157527492074734346110561059412334577029559399632790493 + (85348554188796439520618559825074943104113582133232667602048178265219815 : Int) * 5) * (4124970251818591553845787637460373671730552805297061672885147796998163952465 : Int) = (825420793134662292966760620291200109061631128970078497915039800290958889568 : Int) * 5 * 824994050363718310769157527492074734346110561059412334577029559399632790493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH3)) = N3.frac (825420793134662292966760620291200109061631128970078497915039800290958889568) (4124970251818591553845787637460373671730552805297061672885147796998163952465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4124970251818591553845787637460373671730552805297061672885147796998163952465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4124970251818591553845787637460373671730552805297061672885147796998163952465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (825420793134662292966760620291200109061631128970078497915039800290958889568 : Int) * 4124970251818591553845787637460373671730552805297061672885147796998163952465 = (825420793134662292966760620291200109061631128970078497915039800290958889568 : Int) * 4124970251818591553845787637460373671730552805297061672885147796998163952465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH3)) = q11EdgeS004G002082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 2 3 q11EdgeS004G002082P01LogH3 q11EdgeS004G002082P01LogH2 q11EdgeS004G002082P01LogH3_exact hBridge32
theorem q11EdgeS004G002082P01LogH1_exact : hsum (q11EdgeS004G002082P01LogY ^ 2) 1 5 = q11EdgeS004G002082P01LogH1 := by
  have hBridge1 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt2 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge6 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge8 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogH1 = N3.frac (6307962262778199439733961690182260544159486037210990026338825191054666900520544466723642362130589907) (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P01LogH2 = N3.frac (825420793134662292966760620291200109061631128970078497915039800290958889568) (4124970251818591553845787637460373671730552805297061672885147796998163952465) := rfl
  have hInt19 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4124970251818591553845787637460373671730552805297061672885147796998163952465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3318942326077078602889 : Int) * (825420793134662292966760620291200109061631128970078497915039800290958889568 : Int) * (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 : Int) = (2739524007158743183373943986175185606828612425285553270489213769264201540940451742074036276761952 : Int) * 4585649607527156939981961 * 4124970251818591553845787637460373671730552805297061672885147796998163952465 := rfl
  have hBridge23 : ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH2) = N3.frac (2739524007158743183373943986175185606828612425285553270489213769264201540940451742074036276761952) (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 + (2739524007158743183373943986175185606828612425285553270489213769264201540940451742074036276761952 : Int) * 3) * (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 : Int) = (6307962262778199439733961690182260544159486037210990026338825191054666900520544466723642362130589907 : Int) * 3 * 18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH2)) = N3.frac (6307962262778199439733961690182260544159486037210990026338825191054666900520544466723642362130589907) (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6307962262778199439733961690182260544159486037210990026338825191054666900520544466723642362130589907 : Int) * 18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 = (6307962262778199439733961690182260544159486037210990026338825191054666900520544466723642362130589907 : Int) * 18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH2)) = q11EdgeS004G002082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 1 4 q11EdgeS004G002082P01LogH2 q11EdgeS004G002082P01LogH1 q11EdgeS004G002082P01LogH2_exact hBridge32
theorem q11EdgeS004G002082P01LogH0_exact : hsum (q11EdgeS004G002082P01LogY ^ 2) 0 6 = q11EdgeS004G002082P01LogH0 := by
  have hBridge1 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt2 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge6 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge8 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P01LogH0 = N3.frac (86761562295195416583369184655896150572735084670055786095701337398513277765815122357938575694768174710855643043395942457000588) (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P01LogH1 = N3.frac (6307962262778199439733961690182260544159486037210990026338825191054666900520544466723642362130589907) (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865) := rfl
  have hInt19 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3318942326077078602889 : Int) * (6307962262778199439733961690182260544159486037210990026338825191054666900520544466723642362130589907 : Int) * (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 : Int) = (20935762945231509388894010333710099495295008013821167863324307921053080513432958688289590694898492286229025353400964441323 : Int) * 4585649607527156939981961 * 18915668216313122089651763238588256075657972274357113419205007931856208096938812044944704977561483865 := rfl
  have hBridge23 : ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH1) = N3.frac (20935762945231509388894010333710099495295008013821167863324307921053080513432958688289590694898492286229025353400964441323) (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 + (20935762945231509388894010333710099495295008013821167863324307921053080513432958688289590694898492286229025353400964441323 : Int) * 1) * (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 : Int) = (86761562295195416583369184655896150572735084670055786095701337398513277765815122357938575694768174710855643043395942457000588 : Int) * 1 * 86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH1)) = N3.frac (86761562295195416583369184655896150572735084670055786095701337398513277765815122357938575694768174710855643043395942457000588) (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86761562295195416583369184655896150572735084670055786095701337398513277765815122357938575694768174710855643043395942457000588 : Int) * 86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 = (86761562295195416583369184655896150572735084670055786095701337398513277765815122357938575694768174710855643043395942457000588 : Int) * 86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P01LogY ^ 2) * q11EdgeS004G002082P01LogH1)) = q11EdgeS004G002082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 0 5 q11EdgeS004G002082P01LogH1 q11EdgeS004G002082P01LogH0 q11EdgeS004G002082P01LogH1_exact hBridge32
theorem q11EdgeS004G002082P01LogP0_exact : (q11EdgeS004G002082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P01LogP0 := by
  have hBridge1 : q11EdgeS004G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P01LogP1_exact : (q11EdgeS004G002082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P01LogP1 := by
  have hBridge1 : q11EdgeS004G002082P01LogP1 = N3.frac (3318942326077078602889) (4585649607527156939981961) := rfl
  have hBridge2 : q11EdgeS004G002082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt4 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge8 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge10 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3318942326077078602889 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 1 * 4585649607527156939981961 := rfl
  have hBridge15 : (q11EdgeS004G002082P01LogP0 * (q11EdgeS004G002082P01LogY ^ 2)) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3318942326077078602889 : Int) * 4585649607527156939981961 = (3318942326077078602889 : Int) * 4585649607527156939981961 := rfl
  have hBridge19 : (q11EdgeS004G002082P01LogP0 * (q11EdgeS004G002082P01LogY ^ 2)) = q11EdgeS004G002082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 0 q11EdgeS004G002082P01LogP0 q11EdgeS004G002082P01LogP1 q11EdgeS004G002082P01LogP0_exact hBridge19
theorem q11EdgeS004G002082P01LogP2_exact : (q11EdgeS004G002082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P01LogP2 := by
  have hBridge1 : q11EdgeS004G002082P01LogP2 = N3.frac (11015378163825929151120437070651320159146321) (21028182323013968478589098532849798831919005405521) := rfl
  have hBridge2 : q11EdgeS004G002082P01LogP1 = N3.frac (3318942326077078602889) (4585649607527156939981961) := rfl
  have hBridge3 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt4 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge8 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge10 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge9.trans hBridge8
  have hInt11 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21028182323013968478589098532849798831919005405521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3318942326077078602889 : Int) * (3318942326077078602889 : Int) * (21028182323013968478589098532849798831919005405521 : Int) = (11015378163825929151120437070651320159146321 : Int) * 4585649607527156939981961 * 4585649607527156939981961 := rfl
  have hBridge15 : (q11EdgeS004G002082P01LogP1 * (q11EdgeS004G002082P01LogY ^ 2)) = N3.frac (11015378163825929151120437070651320159146321) (21028182323013968478589098532849798831919005405521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21028182323013968478589098532849798831919005405521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21028182323013968478589098532849798831919005405521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11015378163825929151120437070651320159146321 : Int) * 21028182323013968478589098532849798831919005405521 = (11015378163825929151120437070651320159146321 : Int) * 21028182323013968478589098532849798831919005405521 := rfl
  have hBridge19 : (q11EdgeS004G002082P01LogP1 * (q11EdgeS004G002082P01LogY ^ 2)) = q11EdgeS004G002082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 1 q11EdgeS004G002082P01LogP1 q11EdgeS004G002082P01LogP2 q11EdgeS004G002082P01LogP1_exact hBridge19
theorem q11EdgeS004G002082P01LogP3_exact : (q11EdgeS004G002082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P01LogP3 := by
  have hBridge1 : q11EdgeS004G002082P01LogP3 = N3.frac (36559404825667088315092569695364779902348628337213085557604321369) (96427876016538503856135295421151592326168766877074168976535922527229806681) := rfl
  have hBridge2 : q11EdgeS004G002082P01LogP2 = N3.frac (11015378163825929151120437070651320159146321) (21028182323013968478589098532849798831919005405521) := rfl
  have hBridge3 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt4 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge8 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge10 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge9.trans hBridge8
  have hInt11 : (21028182323013968478589098532849798831919005405521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96427876016538503856135295421151592326168766877074168976535922527229806681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11015378163825929151120437070651320159146321 : Int) * (3318942326077078602889 : Int) * (96427876016538503856135295421151592326168766877074168976535922527229806681 : Int) = (36559404825667088315092569695364779902348628337213085557604321369 : Int) * 21028182323013968478589098532849798831919005405521 * 4585649607527156939981961 := rfl
  have hBridge15 : (q11EdgeS004G002082P01LogP2 * (q11EdgeS004G002082P01LogY ^ 2)) = N3.frac (36559404825667088315092569695364779902348628337213085557604321369) (96427876016538503856135295421151592326168766877074168976535922527229806681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96427876016538503856135295421151592326168766877074168976535922527229806681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96427876016538503856135295421151592326168766877074168976535922527229806681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36559404825667088315092569695364779902348628337213085557604321369 : Int) * 96427876016538503856135295421151592326168766877074168976535922527229806681 = (36559404825667088315092569695364779902348628337213085557604321369 : Int) * 96427876016538503856135295421151592326168766877074168976535922527229806681 := rfl
  have hBridge19 : (q11EdgeS004G002082P01LogP2 * (q11EdgeS004G002082P01LogY ^ 2)) = q11EdgeS004G002082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 2 q11EdgeS004G002082P01LogP2 q11EdgeS004G002082P01LogP3 q11EdgeS004G002082P01LogP2_exact hBridge19
theorem q11EdgeS004G002082P01LogP4_exact : (q11EdgeS004G002082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P01LogP4 := by
  have hBridge1 : q11EdgeS004G002082P01LogP4 = N3.frac (121338556092093098440556537944807006312402586970509528660230193154749328914991487835041) (442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441) := rfl
  have hBridge2 : q11EdgeS004G002082P01LogP3 = N3.frac (36559404825667088315092569695364779902348628337213085557604321369) (96427876016538503856135295421151592326168766877074168976535922527229806681) := rfl
  have hBridge3 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt4 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge8 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge10 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge9.trans hBridge8
  have hInt11 : (96427876016538503856135295421151592326168766877074168976535922527229806681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36559404825667088315092569695364779902348628337213085557604321369 : Int) * (3318942326077078602889 : Int) * (442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441 : Int) = (121338556092093098440556537944807006312402586970509528660230193154749328914991487835041 : Int) * 96427876016538503856135295421151592326168766877074168976535922527229806681 * 4585649607527156939981961 := rfl
  have hBridge15 : (q11EdgeS004G002082P01LogP3 * (q11EdgeS004G002082P01LogY ^ 2)) = N3.frac (121338556092093098440556537944807006312402586970509528660230193154749328914991487835041) (442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121338556092093098440556537944807006312402586970509528660230193154749328914991487835041 : Int) * 442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441 = (121338556092093098440556537944807006312402586970509528660230193154749328914991487835041 : Int) * 442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441 := rfl
  have hBridge19 : (q11EdgeS004G002082P01LogP3 * (q11EdgeS004G002082P01LogY ^ 2)) = q11EdgeS004G002082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 3 q11EdgeS004G002082P01LogP3 q11EdgeS004G002082P01LogP4 q11EdgeS004G002082P01LogP3_exact hBridge19
theorem q11EdgeS004G002082P01LogP5_exact : (q11EdgeS004G002082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P01LogP5 := by
  have hBridge1 : q11EdgeS004G002082P01LogP5 = N3.frac (402715669599125544726994784428562267711982564087618783733344250478045462921563594553209554975018399578033449) (2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801) := rfl
  have hBridge2 : q11EdgeS004G002082P01LogP4 = N3.frac (121338556092093098440556537944807006312402586970509528660230193154749328914991487835041) (442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441) := rfl
  have hBridge3 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt4 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge8 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge10 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge9.trans hBridge8
  have hInt11 : (442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121338556092093098440556537944807006312402586970509528660230193154749328914991487835041 : Int) * (3318942326077078602889 : Int) * (2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801 : Int) = (402715669599125544726994784428562267711982564087618783733344250478045462921563594553209554975018399578033449 : Int) * 442184451809917139758093166616348843327069481738218235773623562043391877590777424427278817657281441 * 4585649607527156939981961 := rfl
  have hBridge15 : (q11EdgeS004G002082P01LogP4 * (q11EdgeS004G002082P01LogY ^ 2)) = N3.frac (402715669599125544726994784428562267711982564087618783733344250478045462921563594553209554975018399578033449) (2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402715669599125544726994784428562267711982564087618783733344250478045462921563594553209554975018399578033449 : Int) * 2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801 = (402715669599125544726994784428562267711982564087618783733344250478045462921563594553209554975018399578033449 : Int) * 2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801 := rfl
  have hBridge19 : (q11EdgeS004G002082P01LogP4 * (q11EdgeS004G002082P01LogY ^ 2)) = q11EdgeS004G002082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 4 q11EdgeS004G002082P01LogP4 q11EdgeS004G002082P01LogP5 q11EdgeS004G002082P01LogP4_exact hBridge19
theorem q11EdgeS004G002082P01LogP6_exact : (q11EdgeS004G002082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P01LogP6 := by
  have hBridge1 : q11EdgeS004G002082P01LogP6 = N3.frac (1336590081207009984156437832504868872543185421146586764569438091273330434993169646712769625213738681656635611266405939383030034161) (9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761) := rfl
  have hBridge2 : q11EdgeS004G002082P01LogP5 = N3.frac (402715669599125544726994784428562267711982564087618783733344250478045462921563594553209554975018399578033449) (2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801) := rfl
  have hBridge3 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hInt4 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge8 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge10 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge9.trans hBridge8
  have hInt11 : (2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402715669599125544726994784428562267711982564087618783733344250478045462921563594553209554975018399578033449 : Int) * (3318942326077078602889 : Int) * (9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761 : Int) = (1336590081207009984156437832504868872543185421146586764569438091273330434993169646712769625213738681656635611266405939383030034161 : Int) * 2027702957896757573157980820285875231841969108982799180131278228091766291344714817125331363471842820693830457564630840085801 * 4585649607527156939981961 := rfl
  have hBridge15 : (q11EdgeS004G002082P01LogP5 * (q11EdgeS004G002082P01LogY ^ 2)) = N3.frac (1336590081207009984156437832504868872543185421146586764569438091273330434993169646712769625213738681656635611266405939383030034161) (9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1336590081207009984156437832504868872543185421146586764569438091273330434993169646712769625213738681656635611266405939383030034161 : Int) * 9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761 = (1336590081207009984156437832504868872543185421146586764569438091273330434993169646712769625213738681656635611266405939383030034161 : Int) * 9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761 := rfl
  have hBridge19 : (q11EdgeS004G002082P01LogP5 * (q11EdgeS004G002082P01LogY ^ 2)) = q11EdgeS004G002082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01LogY ^ 2) 5 q11EdgeS004G002082P01LogP5 q11EdgeS004G002082P01LogP6 q11EdgeS004G002082P01LogP5_exact hBridge19
def q11EdgeS004G002082P01LogPositive : QI := ⟨((732536172019 : Rat) / 549755813888), ((1465072344041 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P01LogPositive_exact : logPos q11EdgeS004G002082P01LogArgument q11EdgeS004G002082P01LogK = q11EdgeS004G002082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P01LogArgument q11EdgeS004G002082P01LogK q11EdgeS004G002082P01LogDown q11EdgeS004G002082P01LogUp q11EdgeS004G002082P01LogY q11EdgeS004G002082P01LogH0 q11EdgeS004G002082P01LogP6 q11EdgeS004G002082P01LogPositive
    q11EdgeS004G002082P01LogDown_exact q11EdgeS004G002082P01LogUp_exact q11EdgeS004G002082P01LogY_exact q11EdgeS004G002082P01LogH0_exact q11EdgeS004G002082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P01LogDown = N3.frac (1041901365443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P01LogUp = N3.frac (260475341361) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G002082P01LogY = N3.frac (-57610262333) (2141412993219) := rfl
  have hBridge7 : q11EdgeS004G002082P01LogH0 = N3.frac (86761562295195416583369184655896150572735084670055786095701337398513277765815122357938575694768174710855643043395942457000588) (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265) := rfl
  have hBridge8 : q11EdgeS004G002082P01LogP6 = N3.frac (1336590081207009984156437832504868872543185421146586764569438091273330434993169646712769625213738681656635611266405939383030034161) (9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1041901365443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1041901365442 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2141412993219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141412993218 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57610262333 : Int) * 1 < (0 : Int) * 2141412993219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57610262332 rfl
  have hBridge16 : q11EdgeS004G002082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082P01LogY) = N3.frac (57610262333) (2141412993219) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57610262333) (2141412993219))
  have hInt18 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57610262333 : Int) * (86761562295195416583369184655896150572735084670055786095701337398513277765815122357938575694768174710855643043395942457000588 : Int) * (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 : Int) = (-4998356364247129534867117293014495569700136425154880586717887891147293696272305338619334870875972280711970018623446748135576447015251804 : Int) * 2141412993219 * 86740626532250185073980290645562440473239789662041964927838013090592224685301689399250286104073276218569414018042541492559265 := rfl
  have hBridge22 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0) = N3.frac (-4998356364247129534867117293014495569700136425154880586717887891147293696272305338619334870875972280711970018623446748135576447015251804) (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4998356364247129534867117293014495569700136425154880586717887891147293696272305338619334870875972280711970018623446748135576447015251804 : Int) * (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 : Int) = (-9996712728494259069734234586028991139400272850309761173435775782294587392544610677238669741751944561423940037246893496271152894030503608 : Int) * 1 * 185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) = N3.frac (-9996712728494259069734234586028991139400272850309761173435775782294587392544610677238669741751944561423940037246893496271152894030503608) (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19911575969039195816175698486457334824290886475985736404380622304269077902392938082996136562937100966454854606255297290665611060820871287075964732582979102304659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57610262333 : Int) * (1336590081207009984156437832504868872543185421146586764569438091273330434993169646712769625213738681656635611266405939383030034161 : Int) * (19911575969039195816175698486457334824290886475985736404380622304269077902392938082996136562937100966454854606255297290665611060820871287075964732582979102304659 : Int) = (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613 : Int) * 2141412993219 * 9298335273060921598403394321987749080485554627135579325887619862732237168439828432061733612688312153748155690108139357185607840195458816884632235761 := rfl
  have hBridge32 : ((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) = N3.frac (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613) (19911575969039195816175698486457334824290886475985736404380622304269077902392938082996136562937100966454854606255297290665611060820871287075964732582979102304659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2141412993219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57610262333 : Int) * (-57610262333 : Int) * (4585649607527156939981961 : Int) = (3318942326077078602889 : Int) * 2141412993219 * 2141412993219 := rfl
  have hBridge37 : (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) = N3.frac (3318942326077078602889) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082P01LogY ^ 2) = (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogY) := pow_two q11EdgeS004G002082P01LogY
  have hBridge39 : (q11EdgeS004G002082P01LogY ^ 2) = N3.frac (3318942326077078602889) (4585649607527156939981961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4585649607527156939981961 - (3318942326077078602889 : Int) * 1) * (4585649607527156939981961 : Int) = (4582330665201079861379072 : Int) * 1 * 4585649607527156939981961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2)) = N3.frac (4582330665201079861379072) (4585649607527156939981961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19911575969039195816175698486457334824290886475985736404380622304269077902392938082996136562937100966454854606255297290665611060820871287075964732582979102304659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4585649607527156939981961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19897164625408826203158925921118730978696814741122128320634165509270183756798721803352287742211517829958802920854912335341703846673363939025879986083297040007168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4582330665201079861379072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613 : Int) * 4585649607527156939981961 * (19897164625408826203158925921118730978696814741122128320634165509270183756798721803352287742211517829958802920854912335341703846673363939025879986083297040007168 : Int) = (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613 : Int) * 19911575969039195816175698486457334824290886475985736404380622304269077902392938082996136562937100966454854606255297290665611060820871287075964732582979102304659 * (4582330665201079861379072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))) = N3.frac (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613) (19897164625408826203158925921118730978696814741122128320634165509270183756798721803352287742211517829958802920854912335341703846673363939025879986083297040007168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19897164625408826203158925921118730978696814741122128320634165509270183756798721803352287742211517829958802920854912335341703846673363939025879986083297040007168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613 : Int) * (9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584 : Int) = (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613 : Int) * 1 * 19897164625408826203158925921118730978696814741122128320634165509270183756798721803352287742211517829958802920854912335341703846673363939025879986083297040007168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2)))) = N3.frac (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613) (9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G002082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G002082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((260475341361 : Int) * 1099511627776 - (1041901365443 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G002082P01LogUp - q11EdgeS004G002082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041901365443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1041901365443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1041901365443 : Int) = (1 : Int) * 1099511627776 * (1041901365443 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082P01LogUp - q11EdgeS004G002082P01LogDown) / q11EdgeS004G002082P01LogDown) = N3.frac (1) (1041901365443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9996712728494259069734234586028991139400272850309761173435775782294587392544610677238669741751944561423940037246893496271152894030503608 : Int) * 9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584 - (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613 : Int) * 185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035) * (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) = (-206137094791433401025898643035299005528346994838721664105298936548704753984352815520971522372642830763955553749332249397450929365858573678362854060988330182293997 : Int) * 185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 * 9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) = N3.frac (-206137094791433401025898643035299005528346994838721664105298936548704753984352815520971522372642830763955553749332249397450929365858573678362854060988330182293997) (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-206137094791433401025898643035299005528346994838721664105298936548704753984352815520971522372642830763955553749332249397450929365858573678362854060988330182293997 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840) * (365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 : Int) = (486722314480367829179413042042573724868320799814252857959035101677491948370502973448969248808876949331277961460241903151190887405335970796274482739519903959356166285095306087331 : Int) * 3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) + ((q11EdgeS004G002082P01LogK : Rat) * L2.lo)) = N3.frac (486722314480367829179413042042573724868320799814252857959035101677491948370502973448969248808876949331277961460241903151190887405335970796274482739519903959356166285095306087331) (365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9996712728494259069734234586028991139400272850309761173435775782294587392544610677238669741751944561423940037246893496271152894030503608 : Int) * 9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584 + (77001305210021618465802557241411410246978852983715949154391038232659364366549506410295589209557576645948352595247456517925656436433161557613 : Int) * 185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035) * (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) = (-206137094791433400966607638023582359309679025762834878215125219751243473135471716081823811810399710828027950057972915380070697867518032159560098604934795782931987 : Int) * 185747504696117277054638851145525451473562928850523256543709818950694800872720071010485997100665676575314498542499336448859339480400624035 * 9948582312704413101579462960559365489348407370561064160317082754635091878399360901676143871105758914979401460427456167670851923336681969512939993041648520003584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) = N3.frac (-206137094791433400966607638023582359309679025762834878215125219751243473135471716081823811810399710828027950057972915380070697867518032159560098604934795782931987) (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041901365443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-206137094791433400966607638023582359309679025762834878215125219751243473135471716081823811810399710828027950057972915380070697867518032159560098604934795782931987 : Int) * 1041901365443 + (1 : Int) * 3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840) * (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) = (-206137094787757233224219992016198190023612135237481257687970659580192534254362807611536408458348247006961818035451980227741958618700898204410100105670873077401107 : Int) * 3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 * 1041901365443 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) + ((q11EdgeS004G002082P01LogUp - q11EdgeS004G002082P01LogDown) / q11EdgeS004G002082P01LogDown)) = N3.frac (-206137094787757233224219992016198190023612135237481257687970659580192534254362807611536408458348247006961818035451980227741958618700898204410100105670873077401107) (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-206137094787757233224219992016198190023612135237481257687970659580192534254362807611536408458348247006961818035451980227741958618700898204410100105670873077401107 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840) * (365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 : Int) = (486722314480718415861669650948354823576755004495732418605485769120180340927020971346165459160884061038134151807401451294028708399873974405269854551986210857608448789619734393949 : Int) * 3830204190391199044108093239815355713399136837666009701722076860534510373183753947145315390375717182267069562264570624553277990484622558262481897321034680201379840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) + ((q11EdgeS004G002082P01LogUp - q11EdgeS004G002082P01LogDown) / q11EdgeS004G002082P01LogDown)) + ((q11EdgeS004G002082P01LogK : Rat) * L2.hi)) = N3.frac (486722314480718415861669650948354823576755004495732418605485769120180340927020971346165459160884061038134151807401451294028708399873974405269854551986210857608448789619734393949) (365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1465072344038 : Int) * 365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 ≤ (486722314480367829179413042042573724868320799814252857959035101677491948370502973448969248808876949331277961460241903151190887405335970796274482739519903959356166285095306087331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354975518407141860824785605352815175249337133034318198123369971041012090495446075573921353025962042018582028483217468877451699919525719304865526757992084076070883378269421305856 rfl
  have hInt115 : (486722314480367829179413042042573724868320799814252857959035101677491948370502973448969248808876949331277961460241903151190887405335970796274482739519903959356166285095306087331 : Int) * 1099511627776 < ((1465072344038 : Int)+1) * 365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10301217889626236490820820868589445245423078687675219780728240298414939417860537122279531828899902396230971458090612230000501016278891735486521860423241107929116621730578694143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) + ((q11EdgeS004G002082P01LogK : Rat) * L2.lo))) = N3.frac (1465072344038) 1099511627776 := root129_rdn_cert (1465072344038 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1465072344041 : Int)-1) * 365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 < (486722314480718415861669650948354823576755004495732418605485769120180340927020971346165459160884061038134151807401451294028708399873974405269854551986210857608448789619734393949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9896179498157021122766810554229543789368036042615559107135237720143977255583200775360924849953741336449345112851624343934851267780394799337936373706179765131135543637834727423 rfl
  have hInt119 : (486722314480718415861669650948354823576755004495732418605485769120180340927020971346165459160884061038134151807401451294028708399873974405269854551986210857608448789619734393949 : Int) * 1099511627776 ≤ (1465072344041 : Int) * 365276736296768097315606426221404620494760211721993417904098211339427029913306612696200884854861944414812999941308081107452200935804611040352048618415325184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355380556798611076192839615667175076705392175679377858796962973619283052657723411920839960004908203078363654828456456763517349668024216241014112244709145418868864456362165272576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) + ((q11EdgeS004G002082P01LogUp - q11EdgeS004G002082P01LogDown) / q11EdgeS004G002082P01LogDown)) + ((q11EdgeS004G002082P01LogK : Rat) * L2.hi))) = N3.frac (1465072344041) 1099511627776 := root129_rup_cert (1465072344041 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082P01LogPositive.lo = N3.frac (732536172019) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G002082P01LogPositive.hi = N3.frac (1465072344041) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1465072344038 : Int) * 549755813888 = (732536172019 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) + ((q11EdgeS004G002082P01LogK : Rat) * L2.lo))) = q11EdgeS004G002082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1465072344041 : Int) * 1099511627776 = (1465072344041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082P01LogY * q11EdgeS004G002082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P01LogY) * q11EdgeS004G002082P01LogP6) / ((1 : Rat) - (q11EdgeS004G002082P01LogY ^ 2))))) + ((q11EdgeS004G002082P01LogUp - q11EdgeS004G002082P01LogDown) / q11EdgeS004G002082P01LogDown)) + ((q11EdgeS004G002082P01LogK : Rat) * L2.hi))) = q11EdgeS004G002082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082P01LogValue : QI := ⟨((732536172019 : Rat) / 549755813888), ((1465072344041 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P01LogValue_exact : logI q11EdgeS004G002082P01LogArgument = q11EdgeS004G002082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P01LogArgument q11EdgeS004G002082P01LogK q11EdgeS004G002082P01LogPositive q11EdgeS004G002082P01LogValue q11EdgeS004G002082P01LogK_exact q11EdgeS004G002082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P01LogArgument = N3.frac (43494727336638239900980577078666937443249) (11474924604116174638656557479669506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11474924604116174638656557479669506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11474924604116174638656557479669506249999 rfl
  have hInt7 : (0 : Int) * 11474924604116174638656557479669506250000 < (43494727336638239900980577078666937443249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43494727336638239900980577078666937443248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P01LogPositive.lo = N3.frac (732536172019) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G002082P01LogPositive.hi = N3.frac (1465072344041) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G002082P01LogValue.lo = N3.frac (732536172019) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G002082P01LogValue.hi = N3.frac (1465072344041) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (732536172019 : Int) * 549755813888 = (732536172019 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G002082P01LogPositive.lo = q11EdgeS004G002082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1465072344041 : Int) * 1099511627776 = (1465072344041 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G002082P01LogPositive.hi = q11EdgeS004G002082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P01AtanMagnitude : Rat := ((199400011667497039943 : Rat) / 61109432035000000000)
def q11EdgeS004G002082P01AtanReduced : Rat := ((61109432035000000000 : Rat) / 199400011667497039943)
def q11EdgeS004G002082P01AtanRatio : Rat := ((45037716472502960057 : Rat) / 858709478704988159772)
def q11EdgeS004G002082P01AtanDown : Rat := ((57667341723 : Rat) / 1099511627776)
def q11EdgeS004G002082P01AtanUp : Rat := ((14416835431 : Rat) / 274877906944)
def q11EdgeS004G002082P01AtanIndex : Nat := 1
theorem q11EdgeS004G002082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P01AtanArgument = q11EdgeS004G002082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P01AtanArgument = N3.frac (199400011667497039943) (61109432035000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61109432035000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61109432034999999999 rfl
  have hInt5 : (0 : Int) * 61109432035000000000 ≤ (199400011667497039943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199400011667497039943 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P01AtanMagnitude = N3.frac (199400011667497039943) (61109432035000000000) := rfl
  have hInt8 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199400011667497039943 : Int) * 61109432035000000000 = (199400011667497039943 : Int) * 61109432035000000000 := rfl
  have hBridge11 : q11EdgeS004G002082P01AtanArgument = q11EdgeS004G002082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P01AtanMagnitude = q11EdgeS004G002082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P01AtanMagnitude = N3.frac (199400011667497039943) (61109432035000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61109432035000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61109432034999999999 rfl
  have hInt5 : (1 : Int) * 61109432035000000000 < (199400011667497039943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138290579632497039942 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (61109432035000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 61109432035000000000 * (199400011667497039943 : Int) = (61109432035000000000 : Int) * 1 * (199400011667497039943 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P01AtanMagnitude) = N3.frac (61109432035000000000) (199400011667497039943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P01AtanReduced = N3.frac (61109432035000000000) (199400011667497039943) := rfl
  have hInt14 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61109432035000000000 : Int) * 199400011667497039943 = (61109432035000000000 : Int) * 199400011667497039943 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P01AtanMagnitude) = q11EdgeS004G002082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P01AtanIndex_exact : atIdx q11EdgeS004G002082P01AtanReduced = q11EdgeS004G002082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P01AtanReduced = N3.frac (61109432035000000000) (199400011667497039943) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (199400011667497039943 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199400011667497039942 rfl
  have hInt12 : (1 : Int) * 199400011667497039943 ≤ (61109432035000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289475444612502960057 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (199400011667497039943 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199400011667497039942 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (61109432035000000000 : Int) * 8 < (3 : Int) * 199400011667497039943 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109324578722491119828 rfl
  have hBridge25 : q11EdgeS004G002082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G002082P01AtanIndex]
theorem q11EdgeS004G002082P01AtanRatio_exact : (q11EdgeS004G002082P01AtanReduced - (q11EdgeS004G002082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P01AtanReduced * ((q11EdgeS004G002082P01AtanIndex : Rat) / 4)) = q11EdgeS004G002082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P01AtanReduced = N3.frac (61109432035000000000) (199400011667497039943) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G002082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G002082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (797600046669988159772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((61109432035000000000 : Int) * 4 - (1 : Int) * 199400011667497039943) * (797600046669988159772 : Int) = (45037716472502960057 : Int) * 199400011667497039943 * 4 := rfl
  have hBridge16 : (q11EdgeS004G002082P01AtanReduced - ((q11EdgeS004G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (45037716472502960057) (797600046669988159772) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61109432035000000000 : Int) * (1 : Int) * (199400011667497039943 : Int) = (15277358008750000000 : Int) * 199400011667497039943 * 4 := rfl
  have hBridge22 : (q11EdgeS004G002082P01AtanReduced * ((q11EdgeS004G002082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (15277358008750000000) (199400011667497039943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 199400011667497039943 + (15277358008750000000 : Int) * 1) * (199400011667497039943 : Int) = (214677369676247039943 : Int) * 1 * 199400011667497039943 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P01AtanReduced * ((q11EdgeS004G002082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (214677369676247039943) (199400011667497039943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (797600046669988159772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199400011667497039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (858709478704988159772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214677369676247039943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (45037716472502960057 : Int) * 199400011667497039943 * (858709478704988159772 : Int) = (45037716472502960057 : Int) * 797600046669988159772 * (214677369676247039943 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P01AtanReduced - ((q11EdgeS004G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P01AtanReduced * ((q11EdgeS004G002082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (45037716472502960057) (858709478704988159772) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P01AtanRatio = N3.frac (45037716472502960057) (858709478704988159772) := rfl
  have hInt35 : (858709478704988159772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (858709478704988159772 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (45037716472502960057 : Int) * 858709478704988159772 = (45037716472502960057 : Int) * 858709478704988159772 := rfl
  have hBridge38 : ((q11EdgeS004G002082P01AtanReduced - ((q11EdgeS004G002082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P01AtanReduced * ((q11EdgeS004G002082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P01AtanDown_exact : rdn q11EdgeS004G002082P01AtanRatio = q11EdgeS004G002082P01AtanDown := by
  have hBridge1 : q11EdgeS004G002082P01AtanRatio = N3.frac (45037716472502960057) (858709478704988159772) := rfl
  have hInt2 : 0 < (858709478704988159772 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57667341723 : Int) * 858709478704988159772 ≤ (45037716472502960057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 735954643009533976076 rfl
  have hInt4 : (45037716472502960057 : Int) * 1099511627776 < ((57667341723 : Int)+1) * 858709478704988159772 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122754835695454183695 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P01AtanRatio) = N3.frac (57667341723) 1099511627776 := root129_rdn_cert (57667341723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57667341723 : Int) * 1099511627776 = (57667341723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P01AtanRatio) = q11EdgeS004G002082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P01AtanUp_exact : rup q11EdgeS004G002082P01AtanRatio = q11EdgeS004G002082P01AtanUp := by
  have hBridge1 : q11EdgeS004G002082P01AtanRatio = N3.frac (45037716472502960057) (858709478704988159772) := rfl
  have hInt2 : 0 < (858709478704988159772 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57667341724 : Int)-1) * 858709478704988159772 < (45037716472502960057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735954643009533976075 rfl
  have hInt4 : (45037716472502960057 : Int) * 1099511627776 ≤ (57667341724 : Int) * 858709478704988159772 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122754835695454183696 rfl
  have hBridge5 : (rup q11EdgeS004G002082P01AtanRatio) = N3.frac (57667341724) 1099511627776 := root129_rup_cert (57667341724 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P01AtanUp = N3.frac (14416835431) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57667341724 : Int) * 274877906944 = (14416835431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P01AtanRatio) = q11EdgeS004G002082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P01AtanH0 : Rat := ((993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G002082P01AtanH1 : Rat := ((821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G002082P01AtanH2 : Rat := ((135780480527917889161430118046209577559084330033184489089643726237459313157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G002082P01AtanH3 : Rat := ((16042199440709140368620709059956635087965469897111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G002082P01AtanH4 : Rat := ((13268254315048345612289375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G002082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P01AtanP1 : Rat := ((3325522301397256608729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G002082P01AtanP2 : Rat := ((11059098577090506024253654344036865798995441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G002082P01AtanP3 : Rat := ((36777278951465145475365058196737674928700986793892754866591804489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G002082P01AtanP4 : Rat := ((122303661337805255017075223826802145054783449377201007794194975978826980258644738784481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G002082P01AtanP5 : Rat := ((406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G002082P01AtanP6 : Rat := ((1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G002082P01AtanH6_exact : hsum (-q11EdgeS004G002082P01AtanDown ^ 2) 6 0 = q11EdgeS004G002082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge8 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (-3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P01AtanH5_exact : hsum (-q11EdgeS004G002082P01AtanDown ^ 2) 5 1 = q11EdgeS004G002082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge8 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (-3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3325522301397256608729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH6)) = q11EdgeS004G002082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P01AtanDown ^ 2) 5 0 q11EdgeS004G002082P01AtanH6 q11EdgeS004G002082P01AtanH5 q11EdgeS004G002082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a25e7254937ba6bd : q11EdgeS004G002082P01AtanH4 = N3.frac (13268254315048345612289375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanH4_exact : hsum (-q11EdgeS004G002082P01AtanDown ^ 2) 4 2 = q11EdgeS004G002082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge8 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (-3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P01AtanH4 = N3.frac (13268254315048345612289375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a25e7254937ba6bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3325522301397256608729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3325522301397256608729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH5) = N3.frac (-3325522301397256608729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3325522301397256608729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268254315048345612289375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH5)) = N3.frac (13268254315048345612289375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268254315048345612289375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268254315048345612289375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH5)) = q11EdgeS004G002082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P01AtanDown ^ 2) 4 1 q11EdgeS004G002082P01AtanH5 q11EdgeS004G002082P01AtanH4 q11EdgeS004G002082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5b1cb6da8fb69d8 : q11EdgeS004G002082P01AtanH3 = N3.frac (16042199440709140368620709059956635087965469897111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanH3_exact : hsum (-q11EdgeS004G002082P01AtanDown ^ 2) 3 3 = q11EdgeS004G002082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge8 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (-3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P01AtanH3 = N3.frac (16042199440709140368620709059956635087965469897111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5b1cb6da8fb69d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P01AtanH4 = N3.frac (13268254315048345612289375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a25e7254937ba6bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3325522301397256608729 : Int) * (13268254315048345612289375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4902652847255961659974871417496875464255439375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH4) = N3.frac (-4902652847255961659974871417496875464255439375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4902652847255961659974871417496875464255439375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16042199440709140368620709059956635087965469897111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH4)) = N3.frac (16042199440709140368620709059956635087965469897111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16042199440709140368620709059956635087965469897111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16042199440709140368620709059956635087965469897111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH4)) = q11EdgeS004G002082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P01AtanDown ^ 2) 3 2 q11EdgeS004G002082P01AtanH4 q11EdgeS004G002082P01AtanH3 q11EdgeS004G002082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4361c615e7b12334 : q11EdgeS004G002082P01AtanH2 = N3.frac (135780480527917889161430118046209577559084330033184489089643726237459313157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanH2_exact : hsum (-q11EdgeS004G002082P01AtanDown ^ 2) 2 4 = q11EdgeS004G002082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge8 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (-3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P01AtanH2 = N3.frac (135780480527917889161430118046209577559084330033184489089643726237459313157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4361c615e7b12334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P01AtanH3 = N3.frac (16042199440709140368620709059956635087965469897111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5b1cb6da8fb69d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3325522301397256608729 : Int) * (16042199440709140368620709059956635087965469897111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-53348692003540843296757902199029631926386005247634137143990252414481919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH3) = N3.frac (-53348692003540843296757902199029631926386005247634137143990252414481919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-53348692003540843296757902199029631926386005247634137143990252414481919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135780480527917889161430118046209577559084330033184489089643726237459313157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH3)) = N3.frac (135780480527917889161430118046209577559084330033184489089643726237459313157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135780480527917889161430118046209577559084330033184489089643726237459313157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135780480527917889161430118046209577559084330033184489089643726237459313157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH3)) = q11EdgeS004G002082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P01AtanDown ^ 2) 2 3 q11EdgeS004G002082P01AtanH3 q11EdgeS004G002082P01AtanH2 q11EdgeS004G002082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b89d1304a9c4623 : q11EdgeS004G002082P01AtanH1 = N3.frac (821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanH1_exact : hsum (-q11EdgeS004G002082P01AtanDown ^ 2) 1 5 = q11EdgeS004G002082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge8 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (-3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P01AtanH1 = N3.frac (821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b89d1304a9c4623
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P01AtanH2 = N3.frac (135780480527917889161430118046209577559084330033184489089643726237459313157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4361c615e7b12334
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3325522301397256608729 : Int) * (135780480527917889161430118046209577559084330033184489089643726237459313157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-451541016090026886729296726871374333015283444758920631090409273915566134643670179966867430747453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH2) = N3.frac (-451541016090026886729296726871374333015283444758920631090409273915566134643670179966867430747453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-451541016090026886729296726871374333015283444758920631090409273915566134643670179966867430747453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH2)) = N3.frac (821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH2)) = q11EdgeS004G002082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P01AtanDown ^ 2) 1 4 q11EdgeS004G002082P01AtanH2 q11EdgeS004G002082P01AtanH1 q11EdgeS004G002082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d70b08508286281 : q11EdgeS004G002082P01AtanH0 = N3.frac (993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanH0_exact : hsum (-q11EdgeS004G002082P01AtanDown ^ 2) 0 6 = q11EdgeS004G002082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge8 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (-3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P01AtanH0 = N3.frac (993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d70b08508286281
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P01AtanH1 = N3.frac (821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b89d1304a9c4623
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3325522301397256608729 : Int) * (821000385781280301061895466694663441122995390773034554536339791189807896021615601218939801178339401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-910085030790466259511333159785175587255914140492824849623664178463609676855418312208546919004982740077796776524340410443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH1) = N3.frac (-910085030790466259511333159785175587255914140492824849623664178463609676855418312208546919004982740077796776524340410443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-910085030790466259511333159785175587255914140492824849623664178463609676855418312208546919004982740077796776524340410443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH1)) = N3.frac (993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P01AtanDown ^ 2)) * q11EdgeS004G002082P01AtanH1)) = q11EdgeS004G002082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P01AtanDown ^ 2) 0 5 q11EdgeS004G002082P01AtanH1 q11EdgeS004G002082P01AtanH0 q11EdgeS004G002082P01AtanH1_exact hBridge33
theorem q11EdgeS004G002082P01AtanP0_exact : (q11EdgeS004G002082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c99dc53ad9ddce54 : q11EdgeS004G002082P01AtanP1 = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanP1_exact : (q11EdgeS004G002082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P01AtanP1 = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c99dc53ad9ddce54
  have hBridge2 : q11EdgeS004G002082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge10 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3325522301397256608729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P01AtanP0 * (q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3325522301397256608729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3325522301397256608729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P01AtanP0 * (q11EdgeS004G002082P01AtanDown ^ 2)) = q11EdgeS004G002082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01AtanDown ^ 2) 0 q11EdgeS004G002082P01AtanP0 q11EdgeS004G002082P01AtanP1 q11EdgeS004G002082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4e3b2fab1496b9b : q11EdgeS004G002082P01AtanP2 = N3.frac (11059098577090506024253654344036865798995441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanP2_exact : (q11EdgeS004G002082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P01AtanP2 = N3.frac (11059098577090506024253654344036865798995441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4e3b2fab1496b9b
  have hBridge2 : q11EdgeS004G002082P01AtanP1 = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c99dc53ad9ddce54
  have hBridge3 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge10 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3325522301397256608729 : Int) * (3325522301397256608729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11059098577090506024253654344036865798995441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P01AtanP1 * (q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (11059098577090506024253654344036865798995441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11059098577090506024253654344036865798995441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11059098577090506024253654344036865798995441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P01AtanP1 * (q11EdgeS004G002082P01AtanDown ^ 2)) = q11EdgeS004G002082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01AtanDown ^ 2) 1 q11EdgeS004G002082P01AtanP1 q11EdgeS004G002082P01AtanP2 q11EdgeS004G002082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a59206e0c5ee19e6 : q11EdgeS004G002082P01AtanP3 = N3.frac (36777278951465145475365058196737674928700986793892754866591804489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanP3_exact : (q11EdgeS004G002082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P01AtanP3 = N3.frac (36777278951465145475365058196737674928700986793892754866591804489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a59206e0c5ee19e6
  have hBridge2 : q11EdgeS004G002082P01AtanP2 = N3.frac (11059098577090506024253654344036865798995441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4e3b2fab1496b9b
  have hBridge3 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge10 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11059098577090506024253654344036865798995441 : Int) * (3325522301397256608729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (36777278951465145475365058196737674928700986793892754866591804489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P01AtanP2 * (q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (36777278951465145475365058196737674928700986793892754866591804489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36777278951465145475365058196737674928700986793892754866591804489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (36777278951465145475365058196737674928700986793892754866591804489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P01AtanP2 * (q11EdgeS004G002082P01AtanDown ^ 2)) = q11EdgeS004G002082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01AtanDown ^ 2) 2 q11EdgeS004G002082P01AtanP2 q11EdgeS004G002082P01AtanP3 q11EdgeS004G002082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2275467631f3e1cc : q11EdgeS004G002082P01AtanP4 = N3.frac (122303661337805255017075223826802145054783449377201007794194975978826980258644738784481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanP4_exact : (q11EdgeS004G002082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P01AtanP4 = N3.frac (122303661337805255017075223826802145054783449377201007794194975978826980258644738784481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2275467631f3e1cc
  have hBridge2 : q11EdgeS004G002082P01AtanP3 = N3.frac (36777278951465145475365058196737674928700986793892754866591804489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a59206e0c5ee19e6
  have hBridge3 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge10 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36777278951465145475365058196737674928700986793892754866591804489 : Int) * (3325522301397256608729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (122303661337805255017075223826802145054783449377201007794194975978826980258644738784481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P01AtanP3 * (q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (122303661337805255017075223826802145054783449377201007794194975978826980258644738784481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122303661337805255017075223826802145054783449377201007794194975978826980258644738784481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (122303661337805255017075223826802145054783449377201007794194975978826980258644738784481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P01AtanP3 * (q11EdgeS004G002082P01AtanDown ^ 2)) = q11EdgeS004G002082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01AtanDown ^ 2) 3 q11EdgeS004G002082P01AtanP3 q11EdgeS004G002082P01AtanP4 q11EdgeS004G002082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_452ee1da6650fddc : q11EdgeS004G002082P01AtanP5 = N3.frac (406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanP5_exact : (q11EdgeS004G002082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P01AtanP5 = N3.frac (406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_452ee1da6650fddc
  have hBridge2 : q11EdgeS004G002082P01AtanP4 = N3.frac (122303661337805255017075223826802145054783449377201007794194975978826980258644738784481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2275467631f3e1cc
  have hBridge3 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge10 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122303661337805255017075223826802145054783449377201007794194975978826980258644738784481 : Int) * (3325522301397256608729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P01AtanP4 * (q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P01AtanP4 * (q11EdgeS004G002082P01AtanDown ^ 2)) = q11EdgeS004G002082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01AtanDown ^ 2) 4 q11EdgeS004G002082P01AtanP4 q11EdgeS004G002082P01AtanP5 q11EdgeS004G002082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e6a5614e541df376 : q11EdgeS004G002082P01AtanP6 = N3.frac (1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanP6_exact : (q11EdgeS004G002082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P01AtanP6 = N3.frac (1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e6a5614e541df376
  have hBridge2 : q11EdgeS004G002082P01AtanP5 = N3.frac (406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_452ee1da6650fddc
  have hBridge3 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57667341723 : Int) * (57667341723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3325522301397256608729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P01AtanDown ^ 2) = (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanDown) := pow_two q11EdgeS004G002082P01AtanDown
  have hBridge10 : (q11EdgeS004G002082P01AtanDown ^ 2) = N3.frac (3325522301397256608729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (406723553321408807692472419518515411300043265430912523398333930446231419600568250349108238425901979674334649 : Int) * (3325522301397256608729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P01AtanP5 * (q11EdgeS004G002082P01AtanDown ^ 2)) = N3.frac (1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P01AtanP5 * (q11EdgeS004G002082P01AtanDown ^ 2)) = q11EdgeS004G002082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P01AtanDown ^ 2) 5 q11EdgeS004G002082P01AtanP5 q11EdgeS004G002082P01AtanP6 q11EdgeS004G002082P01AtanP5_exact hBridge19
def q11EdgeS004G002082P01AtanSeries : QI := ⟨((900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053 : Rat) / (5005 * 2 ^ 520)), ((900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G002082P01AtanShifted : QI := ⟨((487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461 : Rat) / (477313995361328125 * 2 ^ 520)), ((487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G002082P01AtanPositive : QI := ⟨((2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G002082P01AtanValue : QI := ⟨((1400137385941 : Rat) / 1099511627776), ((1400137385943 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c4f091aa368ba1e1 : q11EdgeS004G002082P01AtanSeries.lo = N3.frac (900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcee77826a3b4a47 : q11EdgeS004G002082P01AtanSeries.hi = N3.frac (900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanSeries_exact : atser q11EdgeS004G002082P01AtanRatio = q11EdgeS004G002082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P01AtanRatio q11EdgeS004G002082P01AtanDown q11EdgeS004G002082P01AtanUp q11EdgeS004G002082P01AtanH0 q11EdgeS004G002082P01AtanP6 q11EdgeS004G002082P01AtanSeries
    q11EdgeS004G002082P01AtanDown_exact q11EdgeS004G002082P01AtanUp_exact q11EdgeS004G002082P01AtanH0_exact q11EdgeS004G002082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P01AtanDown = N3.frac (57667341723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P01AtanUp = N3.frac (14416835431) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G002082P01AtanH0 = N3.frac (993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d70b08508286281
  have hBridge7 : q11EdgeS004G002082P01AtanP6 = N3.frac (1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e6a5614e541df376
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57667341723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57667341723 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (57667341723 : Int) * (993256118032669340758017548061374396029680816098758227590180188089685724799628441620204914093848082362744924432983444539317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (57278439977050365351357729796085853472886338072584610426400727705712321263695109046342312562333796257660660801560668308650411748023191 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanH0) = N3.frac (57278439977050365351357729796085853472886338072584610426400727705712321263695109046342312562333796257660660801560668308650411748023191) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57667341723 : Int) * (1352568247073881230201808848032793604009772100773139764057403299833003466906341484237359645243157978573477578184901019501200551121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (77999015307688603729963339092232085072760270766636243273537869079497639759531716007246836705487242578070643565667137170506819190250637721483 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanP6) = N3.frac (77999015307688603729963339092232085072760270766636243273537869079497639759531716007246836705487242578070643565667137170506819190250637721483) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (77999015307688603729963339092232085072760270766636243273537869079497639759531716007246836705487242578070643565667137170506819190250637721483 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (77999015307688603729963339092232085072760270766636243273537869079497639759531716007246836705487242578070643565667137170506819190250637721483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanP6) / (13 : Rat)) = N3.frac (77999015307688603729963339092232085072760270766636243273537869079497639759531716007246836705487242578070643565667137170506819190250637721483) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((57278439977050365351357729796085853472886338072584610426400727705712321263695109046342312562333796257660660801560668308650411748023191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (77999015307688603729963339092232085072760270766636243273537869079497639759531716007246836705487242578070643565667137170506819190250637721483 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanH0) - ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanP6) / (13 : Rat))) = N3.frac (900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((57278439977050365351357729796085853472886338072584610426400727705712321263695109046342312562333796257660660801560668308650411748023191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (77999015307688603729963339092232085072760270766636243273537869079497639759531716007246836705487242578070643565667137170506819190250637721483 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (900190004941538437596104815124369370878955813382262269255209331425736726717480928365535914755922502313771630687427071277584263858284781886514706635196888829963 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanH0) + ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanP6) / (13 : Rat))) = N3.frac (900190004941538437596104815124369370878955813382262269255209331425736726717480928365535914755922502313771630687427071277584263858284781886514706635196888829963) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14416835431 : Int) * 1099511627776 - (57667341723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G002082P01AtanUp - q11EdgeS004G002082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((900190004941538437596104815124369370878955813382262269255209331425736726717480928365535914755922502313771630687427071277584263858284781886514706635196888829963 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanH0) + ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P01AtanUp - q11EdgeS004G002082P01AtanDown)) = N3.frac (900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082P01AtanSeries.lo = N3.frac (900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f091aa368ba1e1
  have hBridge52 : q11EdgeS004G002082P01AtanSeries.hi = N3.frac (900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcee77826a3b4a47
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanH0) - ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanP6) / (13 : Rat))) = q11EdgeS004G002082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanH0) + ((q11EdgeS004G002082P01AtanDown * q11EdgeS004G002082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P01AtanUp - q11EdgeS004G002082P01AtanDown)) = q11EdgeS004G002082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ea355f25e532e7c3 : q11EdgeS004G002082P01AtanShifted.lo = N3.frac (487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d70bc948b53e3a7c : q11EdgeS004G002082P01AtanShifted.hi = N3.frac (487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanShifted_exact : atanS q11EdgeS004G002082P01AtanReduced = q11EdgeS004G002082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P01AtanReduced q11EdgeS004G002082P01AtanRatio q11EdgeS004G002082P01AtanIndex q11EdgeS004G002082P01AtanSeries q11EdgeS004G002082P01AtanShifted
    q11EdgeS004G002082P01AtanIndex_exact q11EdgeS004G002082P01AtanRatio_exact q11EdgeS004G002082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P01AtanSeries.lo = N3.frac (900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f091aa368ba1e1
  have hBridge9 : q11EdgeS004G002082P01AtanSeries.hi = N3.frac (900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcee77826a3b4a47
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (900190004941538377536863028204144498807184712363556763229800841115829406093321737152353299916501176733707367462250286163188718294589160596263930142205843288053 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G002082P01AtanSeries.lo) = N3.frac (487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (900190004957162789090436356242434265014070610742534002959247512035786807300405913918328841684624634359604408003082005067846904005876499004789544503154871160843 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G002082P01AtanSeries.hi) = N3.frac (487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P01AtanShifted.lo = N3.frac (487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea355f25e532e7c3
  have hBridge21 : q11EdgeS004G002082P01AtanShifted.hi = N3.frac (487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d70bc948b53e3a7c
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G002082P01AtanSeries.lo) = q11EdgeS004G002082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G002082P01AtanSeries.hi) = q11EdgeS004G002082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_daf2de0becad68bc : q11EdgeS004G002082P01AtanPositive.lo = N3.frac (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e730f6e305eaff22 : q11EdgeS004G002082P01AtanPositive.hi = N3.frac (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P01AtanPositive_exact : atanP q11EdgeS004G002082P01AtanMagnitude = q11EdgeS004G002082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P01AtanMagnitude q11EdgeS004G002082P01AtanReduced q11EdgeS004G002082P01AtanShifted q11EdgeS004G002082P01AtanPositive
    q11EdgeS004G002082P01AtanReduced_exact q11EdgeS004G002082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P01AtanMagnitude = N3.frac (199400011667497039943) (61109432035000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61109432035000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61109432034999999999 rfl
  have hInt7 : (1 : Int) * 61109432035000000000 < (199400011667497039943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138290579632497039942 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P01AtanShifted.lo = N3.frac (487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea355f25e532e7c3
  have hBridge24 : q11EdgeS004G002082P01AtanShifted.hi = N3.frac (487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d70bc948b53e3a7c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (487205191696048321637500523224703498492941105847071715874655243386963982110994743138442717097999505189069414562751050344878704052840886631367146741796483613414808260689986587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P01AtanShifted.hi) = N3.frac (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (487205191694558261633463463409559582569787198845730886713785626440059356716068341391769210799836212669808011331860557051848961454326167612144752760731915124810078321076927461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P01AtanShifted.lo) = N3.frac (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P01AtanPositive.lo = N3.frac (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daf2de0becad68bc
  have hBridge46 : q11EdgeS004G002082P01AtanPositive.hi = N3.frac (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e730f6e305eaff22
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P01AtanShifted.hi) = q11EdgeS004G002082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P01AtanShifted.lo) = q11EdgeS004G002082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P01AtanValue_exact : atanI q11EdgeS004G002082P01AtanArgument = q11EdgeS004G002082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P01AtanArgument q11EdgeS004G002082P01AtanMagnitude q11EdgeS004G002082P01AtanPositive q11EdgeS004G002082P01AtanValue
    q11EdgeS004G002082P01AtanMagnitude_exact q11EdgeS004G002082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P01AtanArgument = N3.frac (199400011667497039943) (61109432035000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61109432035000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61109432034999999999 rfl
  have hInt7 : (0 : Int) * 61109432035000000000 ≤ (199400011667497039943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199400011667497039943 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P01AtanPositive.lo = N3.frac (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daf2de0becad68bc
  have hBridge10 : q11EdgeS004G002082P01AtanPositive.hi = N3.frac (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e730f6e305eaff22
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1400137385941 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 496907402790185799755794905093121692054116857376876165252860764377031999166929950992656819428171403647851698138675090183586342594315318195224991369664695830328577462766665728 rfl
  have hInt13 : (2086280694799562448359495990982562996721440317923142346112876126243326812798416551595846832646432422753894677214788182367368986553796012858311050144716287958083516153992903653 : Int) * 1099511627776 < ((1400137385941 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1141424596461833206185806538169091683630312486667677761883526565355082965933609663726419861780943627006167087267168725356526894306900321027965936688817992169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P01AtanPositive.lo) = N3.frac (1400137385941) 1099511627776 := root129_rdn_cert (1400137385941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1400137385943 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 496913713067692979267637272587444423575401280026736561949610566711664526638805675884808611502525126220134255369715777006988686450243267487022271553399778179257458715938258943 rfl
  have hInt17 : (2086280694801052508371724710793967007674302232140794242152167889910454207829024889991180913770098413346751463851724250813668823079339950955234010310286934642804200733898376219 : Int) * 1099511627776 ≤ (1400137385943 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1141418286184326026673964170674768952109028064017817365186776763020450438461733938834268069706589904433884530036128038533124550450972371736168656505082909820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G002082P01AtanPositive.hi) = N3.frac (1400137385943) 1099511627776 := root129_rup_cert (1400137385943 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P01AtanValue.lo = N3.frac (1400137385941) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082P01AtanValue.hi = N3.frac (1400137385943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1400137385941 : Int) * 1099511627776 = (1400137385941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P01AtanPositive.lo) = q11EdgeS004G002082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1400137385943 : Int) * 1099511627776 = (1400137385943 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P01AtanPositive.hi) = q11EdgeS004G002082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P01 : EV := ⟨⟨((115632617791 : Rat) / 1099511627776), ((28908154449 : Rat) / 274877906944)⟩, ⟨((732536172019 : Rat) / 1099511627776), ((1465072344041 : Rat) / 2199023255552)⟩, ⟨((1400137385941 : Rat) / 1099511627776), ((1400137385943 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082P01AtU_exact : edge q11EdgeS004G002082P01U q11EdgeS004G002082Y = q11EdgeS004G002082P01 := by
  refine q11Edge082_exact q11EdgeS004G002082P01U q11EdgeS004G002082Y q11EdgeS004G002082P01LogArgument q11EdgeS004G002082P01AtanArgument q11EdgeS004G002082P01LogValue q11EdgeS004G002082P01AtanValue q11EdgeS004G002082P01
    q11EdgeS004G002082P01LogArgument_exact q11EdgeS004G002082P01AtanArgument_exact q11EdgeS004G002082P01LogValue_exact q11EdgeS004G002082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P01U = N3.frac (199400011667497039943) (107121074509716222500) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (107121074509716222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107121074509716222499 rfl
  have hInt18 : (0 : Int) * 107121074509716222500 ≤ (199400011667497039943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199400011667497039943 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P01LogValue.lo = N3.frac (732536172019) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G002082P01LogValue.hi = N3.frac (1465072344041) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (732536172019 : Int) * (1099511627776 : Int) = (732536172019 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.lo) = N3.frac (732536172019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1465072344041 : Int) * (2199023255552 : Int) = (1465072344041 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.hi) = N3.frac (1465072344041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P01AtanValue.lo = N3.frac (1400137385941) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082P01AtanValue.hi = N3.frac (1400137385943) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((732536172019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366975455757 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.lo) - (1 : Rat)) = N3.frac (-366975455757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199400011667497039943 : Int) * (-366975455757 : Int) * (117780867003292264928808796160000 : Int) = (-73174910159630843776530858301851 : Int) * 107121074509716222500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.lo) - (1 : Rat))) = N3.frac (-73174910159630843776530858301851) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1400137385941 : Int) * (368065209385288327902527488 : Int) = (267380001330700325062296875 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P01AtanValue.lo) = N3.frac (267380001330700325062296875) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-73174910159630843776530858301851 : Int) * 368065209385288327902527488 + (267380001330700325062296875 : Int) * 117780867003292264928808796160000) * (117780867003292264928808796160000 : Int) = (12386690266193260243404141698149 : Int) * 117780867003292264928808796160000 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P01AtanValue.lo)) = N3.frac (12386690266193260243404141698149) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1465072344041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-733950911511 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.hi) - (1 : Rat)) = N3.frac (-733950911511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (107121074509716222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199400011667497039943 : Int) * (-733950911511 : Int) * (235561734006584529857617592320000 : Int) = (-146349820318663487518059225483873 : Int) * 107121074509716222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.hi) - (1 : Rat))) = N3.frac (-146349820318663487518059225483873) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1400137385943 : Int) * (368065209385288327902527488 : Int) = (267380001331082259012515625 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P01AtanValue.hi) = N3.frac (267380001331082259012515625) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-146349820318663487518059225483873 : Int) * 368065209385288327902527488 + (267380001331082259012515625 : Int) * 235561734006584529857617592320000) * (235561734006584529857617592320000 : Int) = (24773380533229158249950774516127 : Int) * 235561734006584529857617592320000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P01AtanValue.hi)) = N3.frac (24773380533229158249950774516127) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117780867003292264928808796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (115632617791 : Int) * 117780867003292264928808796160000 ≤ (12386690266193260243404141698149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54988304046012454663855353626624 rfl
  have hInt80 : (12386690266193260243404141698149 : Int) * 1099511627776 < ((115632617791 : Int)+1) * 117780867003292264928808796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62792562957279810264953442533375 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P01AtanValue.lo))) = N3.frac (115632617791) 1099511627776 := root129_rdn_cert (115632617791 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (235561734006584529857617592320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((115632617796 : Int)-1) * 235561734006584529857617592320000 < (24773380533229158249950774516127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94219690644014738092049198743551 rfl
  have hInt84 : (24773380533229158249950774516127 : Int) * 1099511627776 ≤ (115632617796 : Int) * 235561734006584529857617592320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141342043362569791765568393576448 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P01AtanValue.hi))) = N3.frac (115632617796) 1099511627776 := root129_rup_cert (115632617796 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P01.g.lo = N3.frac (115632617791) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (115632617791 : Int) * 1099511627776 = (115632617791 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P01AtanValue.lo))) = q11EdgeS004G002082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P01.g.hi = N3.frac (28908154449) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (115632617796 : Int) * 274877906944 = (28908154449 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P01AtanValue.hi))) = q11EdgeS004G002082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P01.l.lo = N3.frac (732536172019) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (732536172019 : Int) * 1099511627776 = (732536172019 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.lo) = q11EdgeS004G002082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P01.l.hi = N3.frac (1465072344041) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1465072344041 : Int) * 2199023255552 = (1465072344041 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P01LogValue.hi) = q11EdgeS004G002082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P01.a.lo = N3.frac (1400137385941) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1400137385941 : Int) * 1099511627776 = (1400137385941 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082P01AtanValue.lo = q11EdgeS004G002082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P01.a.hi = N3.frac (1400137385943) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1400137385943 : Int) * 1099511627776 = (1400137385943 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082P01AtanValue.hi = q11EdgeS004G002082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P01_exact : edge (q11EdgeS004G002082X - pinnedEdge 1) q11EdgeS004G002082Y = q11EdgeS004G002082P01 := by
  rw [q11EdgeS004G002082P01U_exact]
  exact q11EdgeS004G002082P01AtU_exact

end Li2Lean.P0.Q11Data
end
