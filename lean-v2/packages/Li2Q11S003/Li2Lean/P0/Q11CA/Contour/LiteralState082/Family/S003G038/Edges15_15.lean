/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G038.Coordinates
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
def q11EdgeS003G038082E2U : Rat := ((1408980840638596320281 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082E2LogArgument : Rat := ((9582601145662650203271170092356433531918961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082E2AtanArgument : Rat := ((1408980840638596320281 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082E2U_exact : q11EdgeS003G038082X - 2 = q11EdgeS003G038082E2U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 1 - (2 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (1408980840638596320281 : Int) * 5289749399758814845000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082X - (2 : Rat)) = N3.frac (1408980840638596320281) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082E2U = N3.frac (1408980840638596320281) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1408980840638596320281 : Int) * 5289749399758814845000 = (1408980840638596320281 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X - (2 : Rat)) = q11EdgeS003G038082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082E2LogArgument_exact : q11EdgeS003G038082E2U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082E2LogArgument := by
  have hBridge1 : q11EdgeS003G038082E2U = N3.frac (1408980840638596320281) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1408980840638596320281 : Int) * (1408980840638596320281 : Int) * (27981448712248741942157856278992374025000000 : Int) = (1985227009286645559948670092356433531918961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082E2U * q11EdgeS003G038082E2U) = N3.frac (1985227009286645559948670092356433531918961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2U ^ 2) = (q11EdgeS003G038082E2U * q11EdgeS003G038082E2U) := pow_two q11EdgeS003G038082E2U
  have hBridge8 : (q11EdgeS003G038082E2U ^ 2) = N3.frac (1985227009286645559948670092356433531918961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt10 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551266691770000000 : Int) * (551266691770000000 : Int) * (1119257948489949677686314251159694961 : Int) = (303894965455040185732900000000000000 : Int) * 1057949879951762969 * 1057949879951762969 := rfl
  have hBridge14 : (q11EdgeS003G038082Y * q11EdgeS003G038082Y) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G038082Y ^ 2) = (q11EdgeS003G038082Y * q11EdgeS003G038082Y) := pow_two q11EdgeS003G038082Y
  have hBridge16 : (q11EdgeS003G038082Y ^ 2) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := hBridge15.trans hBridge14
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1985227009286645559948670092356433531918961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (9582601145662650203271170092356433531918961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082E2U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (9582601145662650203271170092356433531918961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082E2LogArgument = N3.frac (9582601145662650203271170092356433531918961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9582601145662650203271170092356433531918961 : Int) * 27981448712248741942157856278992374025000000 = (9582601145662650203271170092356433531918961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082E2U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082E2AtanArgument_exact : q11EdgeS003G038082E2U / q11EdgeS003G038082Y = q11EdgeS003G038082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G038082E2U = N3.frac (1408980840638596320281) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1408980840638596320281 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (1408980840638596320281 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082E2U / q11EdgeS003G038082Y) = N3.frac (1408980840638596320281) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082E2AtanArgument = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1408980840638596320281 : Int) * 2756333458850000000000 = (1408980840638596320281 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082E2U / q11EdgeS003G038082Y) = q11EdgeS003G038082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082E2LogK : Int := -1
def q11EdgeS003G038082E2LogDown : Rat := ((188270834229 : Rat) / 274877906944)
def q11EdgeS003G038082E2LogUp : Rat := ((753083336917 : Rat) / 1099511627776)
def q11EdgeS003G038082E2LogY : Rat := ((-86607072715 : Rat) / 463148741173)
theorem q11EdgeS003G038082E2LogK_exact : logRed q11EdgeS003G038082E2LogArgument = q11EdgeS003G038082E2LogK := by
  have hBridge1 : q11EdgeS003G038082E2LogArgument = N3.frac (9582601145662650203271170092356433531918961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5343086483763563259906431381210076113613359 : Int) * 9582601145662650203271170092356433531918961 + (1829807569551411461586632084952104526974915 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082E2LogArgument.num = (9582601145662650203271170092356433531918961 : Int) ∧ q11EdgeS003G038082E2LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (-5343086483763563259906431381210076113613359) (1829807569551411461586632084952104526974915) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9582601145662650203271170092356433531918961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9582601145662650203271170092356433531918961 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9582601145662650203271170092356433531918961 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27981448712248741942157856278992374025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27981448712248741942157856278992374025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27981448712248741942157856278992374025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9582601145662650203271170092356433531918961 : Int) * 4 * (6995362178062185485539464069748093506250000 : Int) = (9582601145662650203271170092356433531918961 : Int) * 27981448712248741942157856278992374025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G038082E2LogArgument / pow2z (-2 : Int)) = N3.frac (9582601145662650203271170092356433531918961) (6995362178062185485539464069748093506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (6995362178062185485539464069748093506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6995362178062185485539464069748093506249999 rfl
  have hInt42 : (4 : Int) * 6995362178062185485539464069748093506250000 < (9582601145662650203271170092356433531918961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766354724739208667655653998076926570756882 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G038082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G038082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9582601145662650203271170092356433531918961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G038082E2LogArgument (-2) he hBridge43
theorem q11EdgeS003G038082E2LogDown_exact : rdn (q11EdgeS003G038082E2LogArgument / pow2z q11EdgeS003G038082E2LogK) = q11EdgeS003G038082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G038082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS003G038082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G038082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G038082E2LogArgument = N3.frac (9582601145662650203271170092356433531918961) (27981448712248741942157856278992374025000000) := rfl
  have hInt11 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13990724356124370971078928139496187012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9582601145662650203271170092356433531918961 : Int) * 2 * (13990724356124370971078928139496187012500000 : Int) = (9582601145662650203271170092356433531918961 : Int) * 27981448712248741942157856278992374025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082E2LogArgument / pow2z q11EdgeS003G038082E2LogK) = N3.frac (9582601145662650203271170092356433531918961) (13990724356124370971078928139496187012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (13990724356124370971078928139496187012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (753083336916 : Int) * 13990724356124370971078928139496187012500000 ≤ (9582601145662650203271170092356433531918961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13606175153178976074630437834284658578660736 rfl
  have hInt19 : (9582601145662650203271170092356433531918961 : Int) * 1099511627776 < ((753083336916 : Int)+1) * 13990724356124370971078928139496187012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384549202945394896448490305211528433839263 rfl
  have hBridge20 : (rdn (q11EdgeS003G038082E2LogArgument / pow2z q11EdgeS003G038082E2LogK)) = N3.frac (753083336916) 1099511627776 := root129_rdn_cert (753083336916 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G038082E2LogDown = N3.frac (188270834229) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (753083336916 : Int) * 274877906944 = (188270834229 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G038082E2LogArgument / pow2z q11EdgeS003G038082E2LogK)) = q11EdgeS003G038082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G038082E2LogUp_exact : rup (q11EdgeS003G038082E2LogArgument / pow2z q11EdgeS003G038082E2LogK) = q11EdgeS003G038082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G038082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS003G038082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G038082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G038082E2LogArgument = N3.frac (9582601145662650203271170092356433531918961) (27981448712248741942157856278992374025000000) := rfl
  have hInt18 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13990724356124370971078928139496187012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9582601145662650203271170092356433531918961 : Int) * 2 * (13990724356124370971078928139496187012500000 : Int) = (9582601145662650203271170092356433531918961 : Int) * 27981448712248741942157856278992374025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G038082E2LogArgument / pow2z q11EdgeS003G038082E2LogK) = N3.frac (9582601145662650203271170092356433531918961) (13990724356124370971078928139496187012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (13990724356124370971078928139496187012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((753083336917 : Int)-1) * 13990724356124370971078928139496187012500000 < (9582601145662650203271170092356433531918961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13606175153178976074630437834284658578660735 rfl
  have hInt26 : (9582601145662650203271170092356433531918961 : Int) * 1099511627776 ≤ (753083336917 : Int) * 13990724356124370971078928139496187012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384549202945394896448490305211528433839264 rfl
  have hBridge27 : (rup (q11EdgeS003G038082E2LogArgument / pow2z q11EdgeS003G038082E2LogK)) = N3.frac (753083336917) 1099511627776 := root129_rup_cert (753083336917 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G038082E2LogUp = N3.frac (753083336917) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (753083336917 : Int) * 1099511627776 = (753083336917 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G038082E2LogArgument / pow2z q11EdgeS003G038082E2LogK)) = q11EdgeS003G038082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G038082E2LogY_exact : logCoordinate q11EdgeS003G038082E2LogDown = q11EdgeS003G038082E2LogY := by
  have hBridge1 : q11EdgeS003G038082E2LogDown = N3.frac (188270834229) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((188270834229 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-86607072715 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082E2LogDown - (1 : Rat)) = N3.frac (-86607072715) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((188270834229 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (463148741173 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082E2LogDown + (1 : Rat)) = N3.frac (463148741173) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86607072715 : Int) * 274877906944 * (463148741173 : Int) = (-86607072715 : Int) * 274877906944 * (463148741173 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082E2LogDown - (1 : Rat)) / (q11EdgeS003G038082E2LogDown + (1 : Rat))) = N3.frac (-86607072715) (463148741173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082E2LogDown = ((q11EdgeS003G038082E2LogDown - (1 : Rat)) / (q11EdgeS003G038082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082E2LogDown = N3.frac (-86607072715) (463148741173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt23 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86607072715 : Int) * 463148741173 = (-86607072715 : Int) * 463148741173 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082E2LogDown = q11EdgeS003G038082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082E2LogH0 : Rat := ((318477372506821332346881724781582060884437635505573969052589157798465268920911366810616693179206985214338487776929544732 : Rat) / 314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757)
def q11EdgeS003G038082E2LogH1 : Rat := ((499600007660741264783711588038320496919723818398557059434638346330693486709807488700814143272551 : Rat) / 1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933)
def q11EdgeS003G038082E2LogH2 : Rat := ((7015621969268487237513119300913036093755276318221724025564067078284115552 : Rat) / 34200004789064430119365148233589167734982345158903375190904398303411958385)
def q11EdgeS003G038082E2LogH3 : Rat := ((4682736818060541055953837110408530257366504423359 : Rat) / 31887111953990835513994390836550961922771604597413)
def q11EdgeS003G038082E2LogH4 : Rat := ((2427081386349831676816244 : Rat) / 21236168888563319996176971)
def q11EdgeS003G038082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082E2LogP1 : Rat := ((7500785044261297471225 : Rat) / 214506756450134545415929)
def q11EdgeS003G038082E2LogP2 : Rat := ((56261776280213954264467277086268579703000625 : Rat) / 46013148562757338404032310009453047507606933041)
def q11EdgeS003G038082E2LogP3 : Rat := ((422007490086203841135662765847350364777792415970218924857094515625 : Rat) / 9870131252255246787695569475783309591625496438355952436047445397810089)
def q11EdgeS003G038082E2LogP4 : Rat := ((3165387470204845532323265570044109916033511681729063328304855890069221403933628750390625 : Rat) / 2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681)
def q11EdgeS003G038082E2LogP5 : Rat := ((23742890995804608726592395131364802371162894257878149957870226216080464841313179442630910618027527043447265625 : Rat) / 454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649)
def q11EdgeS003G038082E2LogP6 : Rat := ((178090321688857433259470688829938685192775998679802654510517856512645893379270255577531845072425783533304382916588383714453369140625 : Rat) / 97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921)
theorem q11EdgeS003G038082E2LogH6_exact : hsum (q11EdgeS003G038082E2LogY ^ 2) 6 0 = q11EdgeS003G038082E2LogH6 := by
  have hBridge1 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt2 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge6 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge8 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082E2LogH5_exact : hsum (q11EdgeS003G038082E2LogY ^ 2) 5 1 = q11EdgeS003G038082E2LogH5 := by
  have hBridge1 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt2 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge6 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge8 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7500785044261297471225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214506756450134545415929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH6)) = q11EdgeS003G038082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 5 0 q11EdgeS003G038082E2LogH6 q11EdgeS003G038082E2LogH5 q11EdgeS003G038082E2LogH6_exact hBridge32
theorem q11EdgeS003G038082E2LogH4_exact : hsum (q11EdgeS003G038082E2LogY ^ 2) 4 2 = q11EdgeS003G038082E2LogH4 := by
  have hBridge1 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt2 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge6 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge8 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E2LogH4 = N3.frac (2427081386349831676816244) (21236168888563319996176971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2359574320951479999575219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7500785044261297471225 : Int) * (1 : Int) * (2359574320951479999575219 : Int) = (7500785044261297471225 : Int) * 214506756450134545415929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH5) = N3.frac (7500785044261297471225) (2359574320951479999575219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2359574320951479999575219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21236168888563319996176971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2359574320951479999575219 + (7500785044261297471225 : Int) * 9) * (21236168888563319996176971 : Int) = (2427081386349831676816244 : Int) * 9 * 2359574320951479999575219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH5)) = N3.frac (2427081386349831676816244) (21236168888563319996176971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21236168888563319996176971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21236168888563319996176971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2427081386349831676816244 : Int) * 21236168888563319996176971 = (2427081386349831676816244 : Int) * 21236168888563319996176971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH5)) = q11EdgeS003G038082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 4 1 q11EdgeS003G038082E2LogH5 q11EdgeS003G038082E2LogH4 q11EdgeS003G038082E2LogH5_exact hBridge32
theorem q11EdgeS003G038082E2LogH3_exact : hsum (q11EdgeS003G038082E2LogY ^ 2) 3 3 = q11EdgeS003G038082E2LogH3 := by
  have hBridge1 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt2 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge6 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge8 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E2LogH3 = N3.frac (4682736818060541055953837110408530257366504423359) (31887111953990835513994390836550961922771604597413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E2LogH4 = N3.frac (2427081386349831676816244) (21236168888563319996176971) := rfl
  have hInt19 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21236168888563319996176971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4555301707712976501999198690935851703253086371059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7500785044261297471225 : Int) * (2427081386349831676816244 : Int) * (4555301707712976501999198690935851703253086371059 : Int) = (18205015763937793422091202781811222016202578900 : Int) * 214506756450134545415929 * 21236168888563319996176971 := rfl
  have hBridge23 : ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH4) = N3.frac (18205015763937793422091202781811222016202578900) (4555301707712976501999198690935851703253086371059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4555301707712976501999198690935851703253086371059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31887111953990835513994390836550961922771604597413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4555301707712976501999198690935851703253086371059 + (18205015763937793422091202781811222016202578900 : Int) * 7) * (31887111953990835513994390836550961922771604597413 : Int) = (4682736818060541055953837110408530257366504423359 : Int) * 7 * 4555301707712976501999198690935851703253086371059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH4)) = N3.frac (4682736818060541055953837110408530257366504423359) (31887111953990835513994390836550961922771604597413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31887111953990835513994390836550961922771604597413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31887111953990835513994390836550961922771604597413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4682736818060541055953837110408530257366504423359 : Int) * 31887111953990835513994390836550961922771604597413 = (4682736818060541055953837110408530257366504423359 : Int) * 31887111953990835513994390836550961922771604597413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH4)) = q11EdgeS003G038082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 3 2 q11EdgeS003G038082E2LogH4 q11EdgeS003G038082E2LogH3 q11EdgeS003G038082E2LogH4_exact hBridge32
theorem q11EdgeS003G038082E2LogH2_exact : hsum (q11EdgeS003G038082E2LogY ^ 2) 2 4 = q11EdgeS003G038082E2LogH2 := by
  have hBridge1 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt2 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge6 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge8 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E2LogH2 = N3.frac (7015621969268487237513119300913036093755276318221724025564067078284115552) (34200004789064430119365148233589167734982345158903375190904398303411958385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E2LogH3 = N3.frac (4682736818060541055953837110408530257366504423359) (31887111953990835513994390836550961922771604597413) := rfl
  have hInt19 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31887111953990835513994390836550961922771604597413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6840000957812886023873029646717833546996469031780675038180879660682391677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7500785044261297471225 : Int) * (4682736818060541055953837110408530257366504423359 : Int) * (6840000957812886023873029646717833546996469031780675038180879660682391677 : Int) = (35124202291120242728017930839040509351761457288209797476637483520344775 : Int) * 214506756450134545415929 * 31887111953990835513994390836550961922771604597413 := rfl
  have hBridge23 : ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH3) = N3.frac (35124202291120242728017930839040509351761457288209797476637483520344775) (6840000957812886023873029646717833546996469031780675038180879660682391677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6840000957812886023873029646717833546996469031780675038180879660682391677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34200004789064430119365148233589167734982345158903375190904398303411958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6840000957812886023873029646717833546996469031780675038180879660682391677 + (35124202291120242728017930839040509351761457288209797476637483520344775 : Int) * 5) * (34200004789064430119365148233589167734982345158903375190904398303411958385 : Int) = (7015621969268487237513119300913036093755276318221724025564067078284115552 : Int) * 5 * 6840000957812886023873029646717833546996469031780675038180879660682391677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH3)) = N3.frac (7015621969268487237513119300913036093755276318221724025564067078284115552) (34200004789064430119365148233589167734982345158903375190904398303411958385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34200004789064430119365148233589167734982345158903375190904398303411958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34200004789064430119365148233589167734982345158903375190904398303411958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7015621969268487237513119300913036093755276318221724025564067078284115552 : Int) * 34200004789064430119365148233589167734982345158903375190904398303411958385 = (7015621969268487237513119300913036093755276318221724025564067078284115552 : Int) * 34200004789064430119365148233589167734982345158903375190904398303411958385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH3)) = q11EdgeS003G038082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 2 3 q11EdgeS003G038082E2LogH3 q11EdgeS003G038082E2LogH2 q11EdgeS003G038082E2LogH3_exact hBridge32
theorem q11EdgeS003G038082E2LogH1_exact : hsum (q11EdgeS003G038082E2LogY ^ 2) 1 5 = q11EdgeS003G038082E2LogH1 := by
  have hBridge1 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt2 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge6 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge8 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E2LogH1 = N3.frac (499600007660741264783711588038320496919723818398557059434638346330693486709807488700814143272551) (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E2LogH2 = N3.frac (7015621969268487237513119300913036093755276318221724025564067078284115552) (34200004789064430119365148233589167734982345158903375190904398303411958385) := rfl
  have hInt19 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34200004789064430119365148233589167734982345158903375190904398303411958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7500785044261297471225 : Int) * (7015621969268487237513119300913036093755276318221724025564067078284115552 : Int) * (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 : Int) = (10524534468656012194256738276863920141552414913748059592559778576269197819398263558764658998240 : Int) * 214506756450134545415929 * 34200004789064430119365148233589167734982345158903375190904398303411958385 := rfl
  have hBridge23 : ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH2) = N3.frac (10524534468656012194256738276863920141552414913748059592559778576269197819398263558764658998240) (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 + (10524534468656012194256738276863920141552414913748059592559778576269197819398263558764658998240 : Int) * 3) * (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 : Int) = (499600007660741264783711588038320496919723818398557059434638346330693486709807488700814143272551 : Int) * 3 * 1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH2)) = N3.frac (499600007660741264783711588038320496919723818398557059434638346330693486709807488700814143272551) (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (499600007660741264783711588038320496919723818398557059434638346330693486709807488700814143272551 : Int) * 1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 = (499600007660741264783711588038320496919723818398557059434638346330693486709807488700814143272551 : Int) * 1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH2)) = q11EdgeS003G038082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 1 4 q11EdgeS003G038082E2LogH2 q11EdgeS003G038082E2LogH1 q11EdgeS003G038082E2LogH2_exact hBridge32
theorem q11EdgeS003G038082E2LogH0_exact : hsum (q11EdgeS003G038082E2LogY ^ 2) 0 6 = q11EdgeS003G038082E2LogH0 := by
  have hBridge1 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt2 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge6 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge8 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E2LogH0 = N3.frac (318477372506821332346881724781582060884437635505573969052589157798465268920911366810616693179206985214338487776929544732) (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E2LogH1 = N3.frac (499600007660741264783711588038320496919723818398557059434638346330693486709807488700814143272551) (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933) := rfl
  have hInt19 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7500785044261297471225 : Int) * (499600007660741264783711588038320496919723818398557059434638346330693486709807488700814143272551 : Int) * (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 : Int) = (3747392265574517723469050094564315666698254589895678058160898492525301011329762745044116558686514252763076422254844975 : Int) * 214506756450134545415929 * 1467226419576255757768364549284369730334514210454426999526235703263272866671227675426148452822933 := rfl
  have hBridge23 : ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH1) = N3.frac (3747392265574517723469050094564315666698254589895678058160898492525301011329762745044116558686514252763076422254844975) (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 + (3747392265574517723469050094564315666698254589895678058160898492525301011329762745044116558686514252763076422254844975 : Int) * 1) * (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 : Int) = (318477372506821332346881724781582060884437635505573969052589157798465268920911366810616693179206985214338487776929544732 : Int) * 1 * 314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH1)) = N3.frac (318477372506821332346881724781582060884437635505573969052589157798465268920911366810616693179206985214338487776929544732) (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318477372506821332346881724781582060884437635505573969052589157798465268920911366810616693179206985214338487776929544732 : Int) * 314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 = (318477372506821332346881724781582060884437635505573969052589157798465268920911366810616693179206985214338487776929544732 : Int) * 314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082E2LogY ^ 2) * q11EdgeS003G038082E2LogH1)) = q11EdgeS003G038082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 0 5 q11EdgeS003G038082E2LogH1 q11EdgeS003G038082E2LogH0 q11EdgeS003G038082E2LogH1_exact hBridge32
theorem q11EdgeS003G038082E2LogP0_exact : (q11EdgeS003G038082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082E2LogP0 := by
  have hBridge1 : q11EdgeS003G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082E2LogP1_exact : (q11EdgeS003G038082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082E2LogP1 := by
  have hBridge1 : q11EdgeS003G038082E2LogP1 = N3.frac (7500785044261297471225) (214506756450134545415929) := rfl
  have hBridge2 : q11EdgeS003G038082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt4 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge8 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge10 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7500785044261297471225 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 1 * 214506756450134545415929 := rfl
  have hBridge15 : (q11EdgeS003G038082E2LogP0 * (q11EdgeS003G038082E2LogY ^ 2)) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7500785044261297471225 : Int) * 214506756450134545415929 = (7500785044261297471225 : Int) * 214506756450134545415929 := rfl
  have hBridge19 : (q11EdgeS003G038082E2LogP0 * (q11EdgeS003G038082E2LogY ^ 2)) = q11EdgeS003G038082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 0 q11EdgeS003G038082E2LogP0 q11EdgeS003G038082E2LogP1 q11EdgeS003G038082E2LogP0_exact hBridge19
theorem q11EdgeS003G038082E2LogP2_exact : (q11EdgeS003G038082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082E2LogP2 := by
  have hBridge1 : q11EdgeS003G038082E2LogP2 = N3.frac (56261776280213954264467277086268579703000625) (46013148562757338404032310009453047507606933041) := rfl
  have hBridge2 : q11EdgeS003G038082E2LogP1 = N3.frac (7500785044261297471225) (214506756450134545415929) := rfl
  have hBridge3 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt4 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge8 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge10 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge9.trans hBridge8
  have hInt11 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46013148562757338404032310009453047507606933041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7500785044261297471225 : Int) * (7500785044261297471225 : Int) * (46013148562757338404032310009453047507606933041 : Int) = (56261776280213954264467277086268579703000625 : Int) * 214506756450134545415929 * 214506756450134545415929 := rfl
  have hBridge15 : (q11EdgeS003G038082E2LogP1 * (q11EdgeS003G038082E2LogY ^ 2)) = N3.frac (56261776280213954264467277086268579703000625) (46013148562757338404032310009453047507606933041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46013148562757338404032310009453047507606933041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46013148562757338404032310009453047507606933041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56261776280213954264467277086268579703000625 : Int) * 46013148562757338404032310009453047507606933041 = (56261776280213954264467277086268579703000625 : Int) * 46013148562757338404032310009453047507606933041 := rfl
  have hBridge19 : (q11EdgeS003G038082E2LogP1 * (q11EdgeS003G038082E2LogY ^ 2)) = q11EdgeS003G038082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 1 q11EdgeS003G038082E2LogP1 q11EdgeS003G038082E2LogP2 q11EdgeS003G038082E2LogP1_exact hBridge19
theorem q11EdgeS003G038082E2LogP3_exact : (q11EdgeS003G038082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082E2LogP3 := by
  have hBridge1 : q11EdgeS003G038082E2LogP3 = N3.frac (422007490086203841135662765847350364777792415970218924857094515625) (9870131252255246787695569475783309591625496438355952436047445397810089) := rfl
  have hBridge2 : q11EdgeS003G038082E2LogP2 = N3.frac (56261776280213954264467277086268579703000625) (46013148562757338404032310009453047507606933041) := rfl
  have hBridge3 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt4 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge8 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge10 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge9.trans hBridge8
  have hInt11 : (46013148562757338404032310009453047507606933041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9870131252255246787695569475783309591625496438355952436047445397810089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56261776280213954264467277086268579703000625 : Int) * (7500785044261297471225 : Int) * (9870131252255246787695569475783309591625496438355952436047445397810089 : Int) = (422007490086203841135662765847350364777792415970218924857094515625 : Int) * 46013148562757338404032310009453047507606933041 * 214506756450134545415929 := rfl
  have hBridge15 : (q11EdgeS003G038082E2LogP2 * (q11EdgeS003G038082E2LogY ^ 2)) = N3.frac (422007490086203841135662765847350364777792415970218924857094515625) (9870131252255246787695569475783309591625496438355952436047445397810089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9870131252255246787695569475783309591625496438355952436047445397810089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9870131252255246787695569475783309591625496438355952436047445397810089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (422007490086203841135662765847350364777792415970218924857094515625 : Int) * 9870131252255246787695569475783309591625496438355952436047445397810089 = (422007490086203841135662765847350364777792415970218924857094515625 : Int) * 9870131252255246787695569475783309591625496438355952436047445397810089 := rfl
  have hBridge19 : (q11EdgeS003G038082E2LogP2 * (q11EdgeS003G038082E2LogY ^ 2)) = q11EdgeS003G038082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 2 q11EdgeS003G038082E2LogP2 q11EdgeS003G038082E2LogP3 q11EdgeS003G038082E2LogP2_exact hBridge19
theorem q11EdgeS003G038082E2LogP4_exact : (q11EdgeS003G038082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082E2LogP4 := by
  have hBridge1 : q11EdgeS003G038082E2LogP4 = N3.frac (3165387470204845532323265570044109916033511681729063328304855890069221403933628750390625) (2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681) := rfl
  have hBridge2 : q11EdgeS003G038082E2LogP3 = N3.frac (422007490086203841135662765847350364777792415970218924857094515625) (9870131252255246787695569475783309591625496438355952436047445397810089) := rfl
  have hBridge3 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt4 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge8 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge10 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge9.trans hBridge8
  have hInt11 : (9870131252255246787695569475783309591625496438355952436047445397810089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (422007490086203841135662765847350364777792415970218924857094515625 : Int) * (7500785044261297471225 : Int) * (2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681 : Int) = (3165387470204845532323265570044109916033511681729063328304855890069221403933628750390625 : Int) * 9870131252255246787695569475783309591625496438355952436047445397810089 * 214506756450134545415929 := rfl
  have hBridge15 : (q11EdgeS003G038082E2LogP3 * (q11EdgeS003G038082E2LogY ^ 2)) = N3.frac (3165387470204845532323265570044109916033511681729063328304855890069221403933628750390625) (2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3165387470204845532323265570044109916033511681729063328304855890069221403933628750390625 : Int) * 2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681 = (3165387470204845532323265570044109916033511681729063328304855890069221403933628750390625 : Int) * 2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681 := rfl
  have hBridge19 : (q11EdgeS003G038082E2LogP3 * (q11EdgeS003G038082E2LogY ^ 2)) = q11EdgeS003G038082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 3 q11EdgeS003G038082E2LogP3 q11EdgeS003G038082E2LogP4 q11EdgeS003G038082E2LogP3_exact hBridge19
theorem q11EdgeS003G038082E2LogP5_exact : (q11EdgeS003G038082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082E2LogP5 := by
  have hBridge1 : q11EdgeS003G038082E2LogP5 = N3.frac (23742890995804608726592395131364802371162894257878149957870226216080464841313179442630910618027527043447265625) (454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649) := rfl
  have hBridge2 : q11EdgeS003G038082E2LogP4 = N3.frac (3165387470204845532323265570044109916033511681729063328304855890069221403933628750390625) (2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681) := rfl
  have hBridge3 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt4 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge8 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge10 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge9.trans hBridge8
  have hInt11 : (2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3165387470204845532323265570044109916033511681729063328304855890069221403933628750390625 : Int) * (7500785044261297471225 : Int) * (454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649 : Int) = (23742890995804608726592395131364802371162894257878149957870226216080464841313179442630910618027527043447265625 : Int) * 2117209840658377716837466882084227605100309105994844155160513280322183068789650325290257507681 * 214506756450134545415929 := rfl
  have hBridge15 : (q11EdgeS003G038082E2LogP4 * (q11EdgeS003G038082E2LogY ^ 2)) = N3.frac (23742890995804608726592395131364802371162894257878149957870226216080464841313179442630910618027527043447265625) (454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23742890995804608726592395131364802371162894257878149957870226216080464841313179442630910618027527043447265625 : Int) * 454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649 = (23742890995804608726592395131364802371162894257878149957870226216080464841313179442630910618027527043447265625 : Int) * 454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649 := rfl
  have hBridge19 : (q11EdgeS003G038082E2LogP4 * (q11EdgeS003G038082E2LogY ^ 2)) = q11EdgeS003G038082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 4 q11EdgeS003G038082E2LogP4 q11EdgeS003G038082E2LogP5 q11EdgeS003G038082E2LogP4_exact hBridge19
theorem q11EdgeS003G038082E2LogP6_exact : (q11EdgeS003G038082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082E2LogP6 := by
  have hBridge1 : q11EdgeS003G038082E2LogP6 = N3.frac (178090321688857433259470688829938685192775998679802654510517856512645893379270255577531845072425783533304382916588383714453369140625) (97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921) := rfl
  have hBridge2 : q11EdgeS003G038082E2LogP5 = N3.frac (23742890995804608726592395131364802371162894257878149957870226216080464841313179442630910618027527043447265625) (454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649) := rfl
  have hBridge3 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hInt4 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge8 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge10 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge9.trans hBridge8
  have hInt11 : (454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23742890995804608726592395131364802371162894257878149957870226216080464841313179442630910618027527043447265625 : Int) * (7500785044261297471225 : Int) * (97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921 : Int) = (178090321688857433259470688829938685192775998679802654510517856512645893379270255577531845072425783533304382916588383714453369140625 : Int) * 454155815643934797436381925955292561641759568420892194797154775333246706940233194899816127879538919136472455057250649 * 214506756450134545415929 := rfl
  have hBridge15 : (q11EdgeS003G038082E2LogP5 * (q11EdgeS003G038082E2LogY ^ 2)) = N3.frac (178090321688857433259470688829938685192775998679802654510517856512645893379270255577531845072425783533304382916588383714453369140625) (97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178090321688857433259470688829938685192775998679802654510517856512645893379270255577531845072425783533304382916588383714453369140625 : Int) * 97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921 = (178090321688857433259470688829938685192775998679802654510517856512645893379270255577531845072425783533304382916588383714453369140625 : Int) * 97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921 := rfl
  have hBridge19 : (q11EdgeS003G038082E2LogP5 * (q11EdgeS003G038082E2LogY ^ 2)) = q11EdgeS003G038082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2LogY ^ 2) 5 q11EdgeS003G038082E2LogP5 q11EdgeS003G038082E2LogP6 q11EdgeS003G038082E2LogP5_exact hBridge19
def q11EdgeS003G038082E2LogPositive : QI := ⟨((-589114301439 : Rat) / 549755813888), ((-1178228601317 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082E2LogPositive_exact : logPos q11EdgeS003G038082E2LogArgument q11EdgeS003G038082E2LogK = q11EdgeS003G038082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082E2LogArgument q11EdgeS003G038082E2LogK q11EdgeS003G038082E2LogDown q11EdgeS003G038082E2LogUp q11EdgeS003G038082E2LogY q11EdgeS003G038082E2LogH0 q11EdgeS003G038082E2LogP6 q11EdgeS003G038082E2LogPositive
    q11EdgeS003G038082E2LogDown_exact q11EdgeS003G038082E2LogUp_exact q11EdgeS003G038082E2LogY_exact q11EdgeS003G038082E2LogH0_exact q11EdgeS003G038082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E2LogDown = N3.frac (188270834229) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G038082E2LogUp = N3.frac (753083336917) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082E2LogY = N3.frac (-86607072715) (463148741173) := rfl
  have hBridge7 : q11EdgeS003G038082E2LogH0 = N3.frac (318477372506821332346881724781582060884437635505573969052589157798465268920911366810616693179206985214338487776929544732) (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757) := rfl
  have hBridge8 : q11EdgeS003G038082E2LogP6 = N3.frac (178090321688857433259470688829938685192775998679802654510517856512645893379270255577531845072425783533304382916588383714453369140625) (97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (188270834229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188270834228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (463148741173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463148741172 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86607072715 : Int) * 1 < (0 : Int) * 463148741173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86607072714 rfl
  have hBridge16 : q11EdgeS003G038082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082E2LogY) = N3.frac (86607072715) (463148741173) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86607072715) (463148741173))
  have hInt18 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86607072715 : Int) * (318477372506821332346881724781582060884437635505573969052589157798465268920911366810616693179206985214338487776929544732 : Int) * (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 : Int) = (-27582392958780416964079567141663095039758047510113910525548748848472290860835400329437117580164423894494143271519675780036169187380 : Int) * 463148741173 * 314729980241246814623412674687017745217739380915678290994428259305939967909581604065572576620520470961575411354674699757 := rfl
  have hBridge22 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0) = N3.frac (-27582392958780416964079567141663095039758047510113910525548748848472290860835400329437117580164423894494143271519675780036169187380) (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-27582392958780416964079567141663095039758047510113910525548748848472290860835400329437117580164423894494143271519675780036169187380 : Int) * (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 : Int) = (-55164785917560833928159134283326190079516095020227821051097497696944581721670800658874235160328847788988286543039351560072338374760 : Int) * 1 * 145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) = N3.frac (-55164785917560833928159134283326190079516095020227821051097497696944581721670800658874235160328847788988286543039351560072338374760) (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45119714593068265610771849086287757674912328257723342716013470970023123293703190263443724664517723439591124471566231256465917413523098023172990019971333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86607072715 : Int) * (178090321688857433259470688829938685192775998679802654510517856512645893379270255577531845072425783533304382916588383714453369140625 : Int) * (45119714593068265610771849086287757674912328257723342716013470970023123293703190263443724664517723439591124471566231256465917413523098023172990019971333 : Int) = (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875 : Int) * 463148741173 * 97419490936745726096478449612361109477730084811082403533287841019445471832426126872347483538990358147914716045783195555626965598076910187921 := rfl
  have hBridge32 : ((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) = N3.frac (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875) (45119714593068265610771849086287757674912328257723342716013470970023123293703190263443724664517723439591124471566231256465917413523098023172990019971333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (463148741173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86607072715 : Int) * (-86607072715 : Int) * (214506756450134545415929 : Int) = (7500785044261297471225 : Int) * 463148741173 * 463148741173 := rfl
  have hBridge37 : (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) = N3.frac (7500785044261297471225) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082E2LogY ^ 2) = (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogY) := pow_two q11EdgeS003G038082E2LogY
  have hBridge39 : (q11EdgeS003G038082E2LogY ^ 2) = N3.frac (7500785044261297471225) (214506756450134545415929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214506756450134545415929 - (7500785044261297471225 : Int) * 1) * (214506756450134545415929 : Int) = (207005971405873247944704 : Int) * 1 * 214506756450134545415929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2)) = N3.frac (207005971405873247944704) (214506756450134545415929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (45119714593068265610771849086287757674912328257723342716013470970023123293703190263443724664517723439591124471566231256465917413523098023172990019971333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214506756450134545415929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (43541986758189093514455845610596838080110506437101855731293843804702697805032429772311354619615106577428133038489600946943724303692095848369014343467008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207005971405873247944704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875 : Int) * 214506756450134545415929 * (43541986758189093514455845610596838080110506437101855731293843804702697805032429772311354619615106577428133038489600946943724303692095848369014343467008 : Int) = (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875 : Int) * 45119714593068265610771849086287757674912328257723342716013470970023123293703190263443724664517723439591124471566231256465917413523098023172990019971333 * (207005971405873247944704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))) = N3.frac (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875) (43541986758189093514455845610596838080110506437101855731293843804702697805032429772311354619615106577428133038489600946943724303692095848369014343467008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43541986758189093514455845610596838080110506437101855731293843804702697805032429772311354619615106577428133038489600946943724303692095848369014343467008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875 : Int) * (21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504 : Int) = (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875 : Int) * 1 * 43541986758189093514455845610596838080110506437101855731293843804702697805032429772311354619615106577428133038489600946943724303692095848369014343467008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2)))) = N3.frac (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875) (21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS003G038082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS003G038082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS003G038082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS003G038082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753083336917 : Int) * 274877906944 - (188270834229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G038082E2LogUp - q11EdgeS003G038082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753083336916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188270834229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (753083336916 : Int) = (1 : Int) * 1099511627776 * (188270834229 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082E2LogUp - q11EdgeS003G038082E2LogDown) / q11EdgeS003G038082E2LogDown) = N3.frac (1) (753083336916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-55164785917560833928159134283326190079516095020227821051097497696944581721670800658874235160328847788988286543039351560072338374760 : Int) * 21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504 - (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875 : Int) * 145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961) * (1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808 : Int) = (-634413339868845382651147186264786930934459789904927036331492627366905570008356406528701292665571152227124229037097090889098189813661646976697975409846655 : Int) * 145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 * 21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) = N3.frac (-634413339868845382651147186264786930934459789904927036331492627366905570008356406528701292665571152227124229037097090889098189813661646976697975409846655) (1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-634413339868845382651147186264786930934459789904927036331492627366905570008356406528701292665571152227124229037097090889098189813661646976697975409846655 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808) * (799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 : Int) = (-856581709923462510412365219868563829105159310129251721040269450109156279392006815284972711033366605676598831955035367177003120657003944524934572603643703541373980510347 : Int) * 1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) + ((q11EdgeS003G038082E2LogK : Rat) * L2.hi)) = N3.frac (-856581709923462510412365219868563829105159310129251721040269450109156279392006815284972711033366605676598831955035367177003120657003944524934572603643703541373980510347) (799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (186262943354475566700727784000886474009361610869824605072756998497894873943749838470443016983909067025664791331316626273037042854682854462467450247053312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-55164785917560833928159134283326190079516095020227821051097497696944581721670800658874235160328847788988286543039351560072338374760 : Int) * 21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504 + (15423881440344617327571237409905637977482244710368412501042442731296659204944596098439934826415694275909742315485173928081984737638846435546875 : Int) * 145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961) * (186262943354475566700727784000886474009361610869824605072756998497894873943749838470443016983909067025664791331316626273037042854682854462467450247053312 : Int) = (-70490370832618626759786235313201818867665726819184594548306344689596598820963432107470388167313465439900812282999641589375711654337333042257291592847545 : Int) * 145766794158136625044829668334585230463108835059884740533513430654403718818830736208088037809264146645930752621827237821366278994961 * 21770993379094546757227922805298419040055253218550927865646921902351348902516214886155677309807553288714066519244800473471862151846047924184507171733504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) = N3.frac (-70490370832618626759786235313201818867665726819184594548306344689596598820963432107470388167313465439900812282999641589375711654337333042257291592847545) (186262943354475566700727784000886474009361610869824605072756998497894873943749838470443016983909067025664791331316626273037042854682854462467450247053312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (186262943354475566700727784000886474009361610869824605072756998497894873943749838470443016983909067025664791331316626273037042854682854462467450247053312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753083336916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-70490370832618626759786235313201818867665726819184594548306344689596598820963432107470388167313465439900812282999641589375711654337333042257291592847545 : Int) * 753083336916 + (1 : Int) * 186262943354475566700727784000886474009361610869824605072756998497894873943749838470443016983909067025664791331316626273037042854682854462467450247053312) * (1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808 : Int) = (-634413337491341636878069146594399097064502402348434949579838477629939573293960034386939599244582642565935395895727011907967487583418993084064711468799617 : Int) * 186262943354475566700727784000886474009361610869824605072756998497894873943749838470443016983909067025664791331316626273037042854682854462467450247053312 * 753083336916 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) + ((q11EdgeS003G038082E2LogUp - q11EdgeS003G038082E2LogDown) / q11EdgeS003G038082E2LogDown)) = N3.frac (-634413337491341636878069146594399097064502402348434949579838477629939573293960034386939599244582642565935395895727011907967487583418993084064711468799617) (1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-634413337491341636878069146594399097064502402348434949579838477629939573293960034386939599244582642565935395895727011907967487583418993084064711468799617 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808) * (799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 : Int) = (-856581708789780380659846372326479080851211128208008022434856774139653630962111802845129176903993885812982451123209509735882169313360515946991439570492466201323184453493 : Int) * 1676366490190280100306550056007978266084254497828421445654812986481053865493748546233987152855181603230983121981849636457333385692145690162207052223479808 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) + ((q11EdgeS003G038082E2LogUp - q11EdgeS003G038082E2LogDown) / q11EdgeS003G038082E2LogDown)) + ((q11EdgeS003G038082E2LogK : Rat) * L2.lo)) = N3.frac (-856581708789780380659846372326479080851211128208008022434856774139653630962111802845129176903993885812982451123209509735882169313360515946991439570492466201323184453493) (799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1178228602878 : Int) * 799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 ≤ (-856581709923462510412365219868563829105159310129251721040269450109156279392006815284972711033366605676598831955035367177003120657003944524934572603643703541373980510347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506367419847393627127458933055621391313744040015391748225104281691818732362513316496024499650063105645754606962215057163915061986000314995100263802718925495870819401728 rfl
  have hInt115 : (-856581709923462510412365219868563829105159310129251721040269450109156279392006815284972711033366605676598831955035367177003120657003944524934572603643703541373980510347 : Int) * 1099511627776 < ((-1178228602878 : Int)+1) * 799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292986413441886358446571969810731770538260248576194100418586297951933301583404073485239210779691916036499765625870897720296185311356142792512199301281074504129180598271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) + ((q11EdgeS003G038082E2LogK : Rat) * L2.hi))) = N3.frac (-1178228602878) 1099511627776 := root129_rdn_cert (-1178228602878 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1178228601317 : Int)-1) * 799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 < (-856581708789780380659846372326479080851211128208008022434856774139653630962111802845129176903993885812982451123209509735882169313360515946991439570492466201323184453493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11071353325054228756428678786428225169487925161500343519695945735561525247518435059846420285524887747706790801944727741449784369777257561090960110482136492014600978431 rfl
  have hInt119 : (-856581708789780380659846372326479080851211128208008022434856774139653630962111802845129176903993885812982451123209509735882169313360515946991439570492466201323184453493 : Int) * 1099511627776 ≤ (-1178228601317 : Int) * 799353833289279985574030902866353161852004288591585848643690579643752033945917389981263710429755021682254372588085954884211247297356457787612463104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 788282479964225756817602224079924936682516363430085505123994633908190508698398954921417290144230133934547581786141227142761462927579200226521502993517863507985399021568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) + ((q11EdgeS003G038082E2LogUp - q11EdgeS003G038082E2LogDown) / q11EdgeS003G038082E2LogDown)) + ((q11EdgeS003G038082E2LogK : Rat) * L2.lo))) = N3.frac (-1178228601317) 1099511627776 := root129_rup_cert (-1178228601317 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082E2LogPositive.lo = N3.frac (-589114301439) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G038082E2LogPositive.hi = N3.frac (-1178228601317) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1178228602878 : Int) * 549755813888 = (-589114301439 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) + ((q11EdgeS003G038082E2LogK : Rat) * L2.hi))) = q11EdgeS003G038082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1178228601317 : Int) * 1099511627776 = (-1178228601317 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082E2LogY * q11EdgeS003G038082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E2LogY) * q11EdgeS003G038082E2LogP6) / ((1 : Rat) - (q11EdgeS003G038082E2LogY ^ 2))))) + ((q11EdgeS003G038082E2LogUp - q11EdgeS003G038082E2LogDown) / q11EdgeS003G038082E2LogDown)) + ((q11EdgeS003G038082E2LogK : Rat) * L2.lo))) = q11EdgeS003G038082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082E2LogValue : QI := ⟨((-589114301439 : Rat) / 549755813888), ((-1178228601317 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082E2LogValue_exact : logI q11EdgeS003G038082E2LogArgument = q11EdgeS003G038082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082E2LogArgument q11EdgeS003G038082E2LogK q11EdgeS003G038082E2LogPositive q11EdgeS003G038082E2LogValue q11EdgeS003G038082E2LogK_exact q11EdgeS003G038082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E2LogArgument = N3.frac (9582601145662650203271170092356433531918961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (9582601145662650203271170092356433531918961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9582601145662650203271170092356433531918960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082E2LogPositive.lo = N3.frac (-589114301439) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G038082E2LogPositive.hi = N3.frac (-1178228601317) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082E2LogValue.lo = N3.frac (-589114301439) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G038082E2LogValue.hi = N3.frac (-1178228601317) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-589114301439 : Int) * 549755813888 = (-589114301439 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G038082E2LogPositive.lo = q11EdgeS003G038082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1178228601317 : Int) * 1099511627776 = (-1178228601317 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082E2LogPositive.hi = q11EdgeS003G038082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082E2AtanMagnitude : Rat := ((1408980840638596320281 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082E2AtanReduced : Rat := ((1408980840638596320281 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082E2AtanRatio : Rat := ((61628222427192640562 : Rat) / 6921647758338596320281)
def q11EdgeS003G038082E2AtanDown : Rat := ((9789713305 : Rat) / 1099511627776)
def q11EdgeS003G038082E2AtanUp : Rat := ((4894856653 : Rat) / 549755813888)
def q11EdgeS003G038082E2AtanIndex : Nat := 2
theorem q11EdgeS003G038082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082E2AtanArgument = q11EdgeS003G038082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082E2AtanArgument = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (1408980840638596320281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408980840638596320281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082E2AtanMagnitude = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1408980840638596320281 : Int) * 2756333458850000000000 = (1408980840638596320281 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082E2AtanArgument = q11EdgeS003G038082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082E2AtanMagnitude = q11EdgeS003G038082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G038082E2AtanMagnitude = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1408980840638596320281 : Int) * 1 ≤ (1 : Int) * 2756333458850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1347352618211403679719 rfl
  have hBridge6 : q11EdgeS003G038082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082E2AtanReduced = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1408980840638596320281 : Int) * 2756333458850000000000 = (1408980840638596320281 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082E2AtanMagnitude = q11EdgeS003G038082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082E2AtanIndex_exact : atIdx q11EdgeS003G038082E2AtanReduced = q11EdgeS003G038082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G038082E2AtanReduced = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt12 : (1 : Int) * 2756333458850000000000 ≤ (1408980840638596320281 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8515513266258770562248 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt24 : (3 : Int) * 2756333458850000000000 ≤ (1408980840638596320281 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3002846348558770562248 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1408980840638596320281 : Int) * 8 < (5 : Int) * 2756333458850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2509820569141229437751 rfl
  have hBridge37 : q11EdgeS003G038082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G038082E2AtanIndex]
theorem q11EdgeS003G038082E2AtanRatio_exact : (q11EdgeS003G038082E2AtanReduced - (q11EdgeS003G038082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082E2AtanReduced * ((q11EdgeS003G038082E2AtanIndex : Rat) / 4)) = q11EdgeS003G038082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G038082E2AtanReduced = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G038082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G038082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G038082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1408980840638596320281 : Int) * 2 - (1 : Int) * 2756333458850000000000) * (2756333458850000000000 : Int) = (30814111213596320281 : Int) * 2756333458850000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS003G038082E2AtanReduced - ((q11EdgeS003G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (30814111213596320281) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5512666917700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1408980840638596320281 : Int) * (1 : Int) * (5512666917700000000000 : Int) = (1408980840638596320281 : Int) * 2756333458850000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS003G038082E2AtanReduced * ((q11EdgeS003G038082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1408980840638596320281) (5512666917700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5512666917700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5512666917700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5512666917700000000000 + (1408980840638596320281 : Int) * 1) * (5512666917700000000000 : Int) = (6921647758338596320281 : Int) * 1 * 5512666917700000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082E2AtanReduced * ((q11EdgeS003G038082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6921647758338596320281) (5512666917700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5512666917700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6921647758338596320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6921647758338596320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30814111213596320281 : Int) * 5512666917700000000000 * (6921647758338596320281 : Int) = (61628222427192640562 : Int) * 2756333458850000000000 * (6921647758338596320281 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082E2AtanReduced - ((q11EdgeS003G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082E2AtanReduced * ((q11EdgeS003G038082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (61628222427192640562) (6921647758338596320281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082E2AtanRatio = N3.frac (61628222427192640562) (6921647758338596320281) := rfl
  have hInt35 : (6921647758338596320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6921647758338596320281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (61628222427192640562 : Int) * 6921647758338596320281 = (61628222427192640562 : Int) * 6921647758338596320281 := rfl
  have hBridge38 : ((q11EdgeS003G038082E2AtanReduced - ((q11EdgeS003G038082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082E2AtanReduced * ((q11EdgeS003G038082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082E2AtanDown_exact : rdn q11EdgeS003G038082E2AtanRatio = q11EdgeS003G038082E2AtanDown := by
  have hBridge1 : q11EdgeS003G038082E2AtanRatio = N3.frac (61628222427192640562) (6921647758338596320281) := rfl
  have hInt2 : 0 < (6921647758338596320281 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9789713305 : Int) * 6921647758338596320281 ≤ (61628222427192640562 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5533188778573356411407 rfl
  have hInt4 : (61628222427192640562 : Int) * 1099511627776 < ((9789713305 : Int)+1) * 6921647758338596320281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1388458979765239908873 rfl
  have hBridge5 : (rdn q11EdgeS003G038082E2AtanRatio) = N3.frac (9789713305) 1099511627776 := root129_rdn_cert (9789713305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9789713305 : Int) * 1099511627776 = (9789713305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082E2AtanRatio) = q11EdgeS003G038082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082E2AtanUp_exact : rup q11EdgeS003G038082E2AtanRatio = q11EdgeS003G038082E2AtanUp := by
  have hBridge1 : q11EdgeS003G038082E2AtanRatio = N3.frac (61628222427192640562) (6921647758338596320281) := rfl
  have hInt2 : 0 < (6921647758338596320281 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9789713306 : Int)-1) * 6921647758338596320281 < (61628222427192640562 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5533188778573356411406 rfl
  have hInt4 : (61628222427192640562 : Int) * 1099511627776 ≤ (9789713306 : Int) * 6921647758338596320281 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1388458979765239908874 rfl
  have hBridge5 : (rup q11EdgeS003G038082E2AtanRatio) = N3.frac (9789713306) 1099511627776 := root129_rup_cert (9789713306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082E2AtanUp = N3.frac (4894856653) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9789713306 : Int) * 549755813888 = (4894856653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082E2AtanRatio) = q11EdgeS003G038082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082E2AtanH0 : Rat := ((1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G038082E2AtanH1 : Rat := ((493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G038082E2AtanH2 : Rat := ((1224355686454171070272233203957067322189167153638745271952734690360677719893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G038082E2AtanH3 : Rat := ((144679741329601724109804497095999255767022986159199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G038082E2AtanH4 : Rat := ((13297321469381574075560711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082E2AtanP1 : Rat := ((95838486594094023025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082E2AtanP2 : Rat := ((9185015512646339769677988494029230150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082E2AtanP3 : Rat := ((880277986075301874422623882602229550588938485878432968140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082E2AtanP4 : Rat := ((84364509967553903765447418223099391844508132377641618858854128219205560187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082E2AtanP5 : Rat := ((8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082E2AtanP6 : Rat := ((774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082E2AtanH6_exact : hsum (-q11EdgeS003G038082E2AtanDown ^ 2) 6 0 = q11EdgeS003G038082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge8 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (-95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082E2AtanH5_exact : hsum (-q11EdgeS003G038082E2AtanDown ^ 2) 5 1 = q11EdgeS003G038082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge8 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (-95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-95838486594094023025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH6)) = q11EdgeS003G038082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E2AtanDown ^ 2) 5 0 q11EdgeS003G038082E2AtanH6 q11EdgeS003G038082E2AtanH5 q11EdgeS003G038082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b8bb333b833879b : q11EdgeS003G038082E2AtanH4 = N3.frac (13297321469381574075560711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanH4_exact : hsum (-q11EdgeS003G038082E2AtanDown ^ 2) 4 2 = q11EdgeS003G038082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge8 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (-95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E2AtanH4 = N3.frac (13297321469381574075560711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b8bb333b833879b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-95838486594094023025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-95838486594094023025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH5) = N3.frac (-95838486594094023025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-95838486594094023025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297321469381574075560711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH5)) = N3.frac (13297321469381574075560711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297321469381574075560711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297321469381574075560711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH5)) = q11EdgeS003G038082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E2AtanDown ^ 2) 4 1 q11EdgeS003G038082E2AtanH5 q11EdgeS003G038082E2AtanH4 q11EdgeS003G038082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c4bdc745816197e : q11EdgeS003G038082E2AtanH3 = N3.frac (144679741329601724109804497095999255767022986159199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanH3_exact : hsum (-q11EdgeS003G038082E2AtanDown ^ 2) 3 3 = q11EdgeS003G038082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge8 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (-95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E2AtanH3 = N3.frac (144679741329601724109804497095999255767022986159199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c4bdc745816197e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E2AtanH4 = N3.frac (13297321469381574075560711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b8bb333b833879b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-95838486594094023025 : Int) * (13297321469381574075560711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1274395165380684622900191844680454130619370775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH4) = N3.frac (-1274395165380684622900191844680454130619370775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1274395165380684622900191844680454130619370775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144679741329601724109804497095999255767022986159199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH4)) = N3.frac (144679741329601724109804497095999255767022986159199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144679741329601724109804497095999255767022986159199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144679741329601724109804497095999255767022986159199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH4)) = q11EdgeS003G038082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E2AtanDown ^ 2) 3 2 q11EdgeS003G038082E2AtanH4 q11EdgeS003G038082E2AtanH3 q11EdgeS003G038082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_65c8a09166869d54 : q11EdgeS003G038082E2AtanH2 = N3.frac (1224355686454171070272233203957067322189167153638745271952734690360677719893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanH2_exact : hsum (-q11EdgeS003G038082E2AtanDown ^ 2) 2 4 = q11EdgeS003G038082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge8 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (-95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E2AtanH2 = N3.frac (1224355686454171070272233203957067322189167153638745271952734690360677719893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65c8a09166869d54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E2AtanH3 = N3.frac (144679741329601724109804497095999255767022986159199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c4bdc745816197e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-95838486594094023025 : Int) * (144679741329601724109804497095999255767022986159199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-13865887449854025798392811555041855855837379211733205107681427021556975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH3) = N3.frac (-13865887449854025798392811555041855855837379211733205107681427021556975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-13865887449854025798392811555041855855837379211733205107681427021556975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224355686454171070272233203957067322189167153638745271952734690360677719893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH3)) = N3.frac (1224355686454171070272233203957067322189167153638745271952734690360677719893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224355686454171070272233203957067322189167153638745271952734690360677719893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224355686454171070272233203957067322189167153638745271952734690360677719893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH3)) = q11EdgeS003G038082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E2AtanDown ^ 2) 2 3 q11EdgeS003G038082E2AtanH3 q11EdgeS003G038082E2AtanH2 q11EdgeS003G038082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6146e2334a5d3311 : q11EdgeS003G038082E2AtanH1 = N3.frac (493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanH1_exact : hsum (-q11EdgeS003G038082E2AtanDown ^ 2) 1 5 = q11EdgeS003G038082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge8 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (-95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E2AtanH1 = N3.frac (493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6146e2334a5d3311
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E2AtanH2 = N3.frac (1224355686454171070272233203957067322189167153638745271952734690360677719893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_65c8a09166869d54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-95838486594094023025 : Int) * (1224355686454171070272233203957067322189167153638745271952734690360677719893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-23468079208528171827796885307155109449704692085158580436607760482288799291065983374943288507265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH2) = N3.frac (-23468079208528171827796885307155109449704692085158580436607760482288799291065983374943288507265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-23468079208528171827796885307155109449704692085158580436607760482288799291065983374943288507265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH2)) = N3.frac (493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH2)) = q11EdgeS003G038082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E2AtanDown ^ 2) 1 4 q11EdgeS003G038082E2AtanH2 q11EdgeS003G038082E2AtanH1 q11EdgeS003G038082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_69511fa491575192 : q11EdgeS003G038082E2AtanH0 = N3.frac (1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanH0_exact : hsum (-q11EdgeS003G038082E2AtanDown ^ 2) 0 6 = q11EdgeS003G038082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge8 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (-95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E2AtanH0 = N3.frac (1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69511fa491575192
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E2AtanH1 = N3.frac (493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6146e2334a5d3311
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-95838486594094023025 : Int) * (493389537218521700861422217239859383363775039972301631277330003646450467856036901071929298793841791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-47285706548383546053298126915059155217621359523415740825174414366169443460171920768851890186119835391769175710561237775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH1) = N3.frac (-47285706548383546053298126915059155217621359523415740825174414366169443460171920768851890186119835391769175710561237775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-47285706548383546053298126915059155217621359523415740825174414366169443460171920768851890186119835391769175710561237775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH1)) = N3.frac (1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082E2AtanDown ^ 2)) * q11EdgeS003G038082E2AtanH1)) = q11EdgeS003G038082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E2AtanDown ^ 2) 0 5 q11EdgeS003G038082E2AtanH1 q11EdgeS003G038082E2AtanH0 q11EdgeS003G038082E2AtanH1_exact hBridge33
theorem q11EdgeS003G038082E2AtanP0_exact : (q11EdgeS003G038082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a176e85fc4903ff7 : q11EdgeS003G038082E2AtanP1 = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanP1_exact : (q11EdgeS003G038082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G038082E2AtanP1 = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a176e85fc4903ff7
  have hBridge2 : q11EdgeS003G038082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge10 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (95838486594094023025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E2AtanP0 * (q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95838486594094023025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (95838486594094023025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E2AtanP0 * (q11EdgeS003G038082E2AtanDown ^ 2)) = q11EdgeS003G038082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2AtanDown ^ 2) 0 q11EdgeS003G038082E2AtanP0 q11EdgeS003G038082E2AtanP1 q11EdgeS003G038082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f2c327811d5f992f : q11EdgeS003G038082E2AtanP2 = N3.frac (9185015512646339769677988494029230150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanP2_exact : (q11EdgeS003G038082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G038082E2AtanP2 = N3.frac (9185015512646339769677988494029230150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2c327811d5f992f
  have hBridge2 : q11EdgeS003G038082E2AtanP1 = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a176e85fc4903ff7
  have hBridge3 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge10 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95838486594094023025 : Int) * (95838486594094023025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9185015512646339769677988494029230150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E2AtanP1 * (q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (9185015512646339769677988494029230150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9185015512646339769677988494029230150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9185015512646339769677988494029230150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E2AtanP1 * (q11EdgeS003G038082E2AtanDown ^ 2)) = q11EdgeS003G038082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2AtanDown ^ 2) 1 q11EdgeS003G038082E2AtanP1 q11EdgeS003G038082E2AtanP2 q11EdgeS003G038082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c1a5cf025924105a : q11EdgeS003G038082E2AtanP3 = N3.frac (880277986075301874422623882602229550588938485878432968140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanP3_exact : (q11EdgeS003G038082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G038082E2AtanP3 = N3.frac (880277986075301874422623882602229550588938485878432968140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1a5cf025924105a
  have hBridge2 : q11EdgeS003G038082E2AtanP2 = N3.frac (9185015512646339769677988494029230150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2c327811d5f992f
  have hBridge3 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge10 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9185015512646339769677988494029230150625 : Int) * (95838486594094023025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (880277986075301874422623882602229550588938485878432968140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E2AtanP2 * (q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (880277986075301874422623882602229550588938485878432968140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (880277986075301874422623882602229550588938485878432968140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (880277986075301874422623882602229550588938485878432968140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E2AtanP2 * (q11EdgeS003G038082E2AtanDown ^ 2)) = q11EdgeS003G038082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2AtanDown ^ 2) 2 q11EdgeS003G038082E2AtanP2 q11EdgeS003G038082E2AtanP3 q11EdgeS003G038082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a059cf8c142f46ac : q11EdgeS003G038082E2AtanP4 = N3.frac (84364509967553903765447418223099391844508132377641618858854128219205560187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanP4_exact : (q11EdgeS003G038082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G038082E2AtanP4 = N3.frac (84364509967553903765447418223099391844508132377641618858854128219205560187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a059cf8c142f46ac
  have hBridge2 : q11EdgeS003G038082E2AtanP3 = N3.frac (880277986075301874422623882602229550588938485878432968140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1a5cf025924105a
  have hBridge3 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge10 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (880277986075301874422623882602229550588938485878432968140625 : Int) * (95838486594094023025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (84364509967553903765447418223099391844508132377641618858854128219205560187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E2AtanP3 * (q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (84364509967553903765447418223099391844508132377641618858854128219205560187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84364509967553903765447418223099391844508132377641618858854128219205560187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (84364509967553903765447418223099391844508132377641618858854128219205560187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E2AtanP3 * (q11EdgeS003G038082E2AtanDown ^ 2)) = q11EdgeS003G038082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2AtanDown ^ 2) 3 q11EdgeS003G038082E2AtanP3 q11EdgeS003G038082E2AtanP4 q11EdgeS003G038082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17aaeefdaf673397 : q11EdgeS003G038082E2AtanP5 = N3.frac (8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanP5_exact : (q11EdgeS003G038082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G038082E2AtanP5 = N3.frac (8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_17aaeefdaf673397
  have hBridge2 : q11EdgeS003G038082E2AtanP4 = N3.frac (84364509967553903765447418223099391844508132377641618858854128219205560187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a059cf8c142f46ac
  have hBridge3 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge10 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84364509967553903765447418223099391844508132377641618858854128219205560187890625 : Int) * (95838486594094023025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E2AtanP4 * (q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E2AtanP4 * (q11EdgeS003G038082E2AtanDown ^ 2)) = q11EdgeS003G038082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2AtanDown ^ 2) 4 q11EdgeS003G038082E2AtanP4 q11EdgeS003G038082E2AtanP5 q11EdgeS003G038082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_414b040f673e2727 : q11EdgeS003G038082E2AtanP6 = N3.frac (774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanP6_exact : (q11EdgeS003G038082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G038082E2AtanP6 = N3.frac (774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_414b040f673e2727
  have hBridge2 : q11EdgeS003G038082E2AtanP5 = N3.frac (8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_17aaeefdaf673397
  have hBridge3 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9789713305 : Int) * (9789713305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (95838486594094023025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E2AtanDown ^ 2) = (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanDown) := pow_two q11EdgeS003G038082E2AtanDown
  have hBridge10 : (q11EdgeS003G038082E2AtanDown ^ 2) = N3.frac (95838486594094023025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8085366957542726387426990581669008623159221507095464618583995252908895686566323355066466294931640625 : Int) * (95838486594094023025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E2AtanP5 * (q11EdgeS003G038082E2AtanDown ^ 2)) = N3.frac (774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E2AtanP5 * (q11EdgeS003G038082E2AtanDown ^ 2)) = q11EdgeS003G038082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E2AtanDown ^ 2) 5 q11EdgeS003G038082E2AtanP5 q11EdgeS003G038082E2AtanP6 q11EdgeS003G038082E2AtanP5_exact hBridge19
def q11EdgeS003G038082E2AtanSeries : QI := ⟨((275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995 : Rat) / (9009 * 2 ^ 520)), ((275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G038082E2AtanShifted : QI := ⟨((6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G038082E2AtanPositive : QI := ⟨((6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G038082E2AtanValue : QI := ⟨((129893847977 : Rat) / 274877906944), ((259787695955 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_aae2b70ab83e2393 : q11EdgeS003G038082E2AtanSeries.lo = N3.frac (275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a136f46567f664cb : q11EdgeS003G038082E2AtanSeries.hi = N3.frac (275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanSeries_exact : atser q11EdgeS003G038082E2AtanRatio = q11EdgeS003G038082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082E2AtanRatio q11EdgeS003G038082E2AtanDown q11EdgeS003G038082E2AtanUp q11EdgeS003G038082E2AtanH0 q11EdgeS003G038082E2AtanP6 q11EdgeS003G038082E2AtanSeries
    q11EdgeS003G038082E2AtanDown_exact q11EdgeS003G038082E2AtanUp_exact q11EdgeS003G038082E2AtanH0_exact q11EdgeS003G038082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E2AtanDown = N3.frac (9789713305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082E2AtanUp = N3.frac (4894856653) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082E2AtanH0 = N3.frac (1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69511fa491575192
  have hBridge7 : q11EdgeS003G038082E2AtanP6 = N3.frac (774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_414b040f673e2727
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (9789713305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9789713305 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (9789713305 : Int) * (1789451879807679269085498688071172169755268493071128478650821759668302632614210775957575377932949397349689129001403451671793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (17518220876410498581738981689170398977198870560465726778812358229808294669269866165466249792890598113125983403798900734504276425305865 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanH0) = N3.frac (17518220876410498581738981689170398977198870560465726778812358229808294669269866165466249792890598113125983403798900734504276425305865) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9789713305 : Int) * (774889332768789360723214900716742752697050478074745676789105726856088577210595141178267049570730388422598296269775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7585944410909189693414501335920950562340639699464948536553538013254746164577083040561234312025673822108528503662552010963134765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanP6) = N3.frac (7585944410909189693414501335920950562340639699464948536553538013254746164577083040561234312025673822108528503662552010963134765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7585944410909189693414501335920950562340639699464948536553538013254746164577083040561234312025673822108528503662552010963134765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7585944410909189693414501335920950562340639699464948536553538013254746164577083040561234312025673822108528503662552010963134765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanP6) / (13 : Rat)) = N3.frac (7585944410909189693414501335920950562340639699464948536553538013254746164577083040561234312025673822108528503662552010963134765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((17518220876410498581738981689170398977198870560465726778812358229808294669269866165466249792890598113125983403798900734504276425305865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7585944410909189693414501335920950562340639699464948536553538013254746164577083040561234312025673822108528503662552010963134765625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanH0) - ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanP6) / (13 : Rat))) = N3.frac (275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((17518220876410498581738981689170398977198870560465726778812358229808294669269866165466249792890598113125983403798900734504276425305865 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7585944410909189693414501335920950562340639699464948536553538013254746164577083040561234312025673822108528503662552010963134765625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (275316983905660702430305728393493747536700692097858826858442878155485640403673640761784188475600109945459520341920903153818906492585800426273407943342351367245 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanH0) + ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanP6) / (13 : Rat))) = N3.frac (275316983905660702430305728393493747536700692097858826858442878155485640403673640761784188475600109945459520341920903153818906492585800426273407943342351367245) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4894856653 : Int) * 1099511627776 - (9789713305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G038082E2AtanUp - q11EdgeS003G038082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((275316983905660702430305728393493747536700692097858826858442878155485640403673640761784188475600109945459520341920903153818906492585800426273407943342351367245 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanH0) + ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G038082E2AtanUp - q11EdgeS003G038082E2AtanDown)) = N3.frac (275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082E2AtanSeries.lo = N3.frac (275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aae2b70ab83e2393
  have hBridge52 : q11EdgeS003G038082E2AtanSeries.hi = N3.frac (275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a136f46567f664cb
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanH0) - ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanP6) / (13 : Rat))) = q11EdgeS003G038082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanH0) + ((q11EdgeS003G038082E2AtanDown * q11EdgeS003G038082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G038082E2AtanUp - q11EdgeS003G038082E2AtanDown)) = q11EdgeS003G038082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fecc2fb4b9d2df0c : q11EdgeS003G038082E2AtanShifted.lo = N3.frac (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37df9b2a9f00dede : q11EdgeS003G038082E2AtanShifted.hi = N3.frac (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanShifted_exact : atanS q11EdgeS003G038082E2AtanReduced = q11EdgeS003G038082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082E2AtanReduced q11EdgeS003G038082E2AtanRatio q11EdgeS003G038082E2AtanIndex q11EdgeS003G038082E2AtanSeries q11EdgeS003G038082E2AtanShifted
    q11EdgeS003G038082E2AtanIndex_exact q11EdgeS003G038082E2AtanRatio_exact q11EdgeS003G038082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082E2AtanSeries.lo = N3.frac (275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aae2b70ab83e2393
  have hBridge9 : q11EdgeS003G038082E2AtanSeries.hi = N3.frac (275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a136f46567f664cb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (275316983905660702430305717879374794016563777025359975272005398751359016945254969098580502104521925841622426124050146686234989050165294349976320748437566210995 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G038082E2AtanSeries.lo) = N3.frac (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (275316983933784535120102502406010556979907327346347947525711603253575785452938614756811456947263947627958519510099783976291658758250891239168116105666719562829 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G038082E2AtanSeries.hi) = N3.frac (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082E2AtanShifted.lo = N3.frac (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fecc2fb4b9d2df0c
  have hBridge21 : q11EdgeS003G038082E2AtanShifted.hi = N3.frac (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37df9b2a9f00dede
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G038082E2AtanSeries.lo) = q11EdgeS003G038082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G038082E2AtanSeries.hi) = q11EdgeS003G038082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c2aeb00cad32cf82 : q11EdgeS003G038082E2AtanPositive.lo = N3.frac (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a1712a13ac3eccb : q11EdgeS003G038082E2AtanPositive.hi = N3.frac (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E2AtanPositive_exact : atanP q11EdgeS003G038082E2AtanMagnitude = q11EdgeS003G038082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082E2AtanMagnitude q11EdgeS003G038082E2AtanReduced q11EdgeS003G038082E2AtanShifted q11EdgeS003G038082E2AtanPositive
    q11EdgeS003G038082E2AtanReduced_exact q11EdgeS003G038082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E2AtanMagnitude = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hInt5 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1408980840638596320281 : Int) * 1 ≤ (1 : Int) * 2756333458850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1347352618211403679719 rfl
  have hBridge8 : q11EdgeS003G038082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082E2AtanShifted.lo = N3.frac (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fecc2fb4b9d2df0c
  have hBridge10 : q11EdgeS003G038082E2AtanShifted.hi = N3.frac (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37df9b2a9f00dede
  have hBridge11 : q11EdgeS003G038082E2AtanPositive.lo = N3.frac (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2aeb00cad32cf82
  have hBridge12 : q11EdgeS003G038082E2AtanPositive.hi = N3.frac (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a1712a13ac3eccb
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G038082E2AtanShifted.lo = q11EdgeS003G038082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G038082E2AtanShifted.hi = q11EdgeS003G038082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G038082E2AtanValue_exact : atanI q11EdgeS003G038082E2AtanArgument = q11EdgeS003G038082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082E2AtanArgument q11EdgeS003G038082E2AtanMagnitude q11EdgeS003G038082E2AtanPositive q11EdgeS003G038082E2AtanValue
    q11EdgeS003G038082E2AtanMagnitude_exact q11EdgeS003G038082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E2AtanArgument = N3.frac (1408980840638596320281) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (1408980840638596320281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408980840638596320281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082E2AtanPositive.lo = N3.frac (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2aeb00cad32cf82
  have hBridge10 : q11EdgeS003G038082E2AtanPositive.hi = N3.frac (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a1712a13ac3eccb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (519575391908 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9561937201104470017494173500470563390244859419042422095881152073594608111937949777607611009103094588163282503122825693397727693012418065856287755422805356324392176848667148288 rfl
  have hInt13 : (6967759796035012530458019522497507423039936557759397248413190690563646453380002753484796155540404382185752447576380604129876144281502817441001649258872633443681846704134288463 : Int) * 1099511627776 < ((519575391908 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5183050792163701035980239488889356990915004677358563248346333893994426573966906754864079121778940687722886565529768646463291439098522687152430597103538835675607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS003G038082E2AtanPositive.lo) = N3.frac (519575391908) 1099511627776 := root129_rdn_cert (519575391908 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((519575391910 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1912387443463352255987286777746432577214468309243079166644935602480779884471940400687044737203466411581257352564983519001689176081611724931221402756423288326031576263406125055 rfl
  have hInt17 : (1393551959209684603786069471667421987692597251362675243978988271609177072021778158262851663713095368803285339377127732853425017993449279691338682374831880373532487095804782781 : Int) * 1099511627776 ≤ (519575391910 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1036610155190281954707595820125551499017504510037117902200561591037027052709030905807293288972940643595976461165535348970514650340576425670522267748845550073968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS003G038082E2AtanPositive.hi) = N3.frac (519575391910) 1099511627776 := root129_rup_cert (519575391910 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082E2AtanValue.lo = N3.frac (129893847977) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G038082E2AtanValue.hi = N3.frac (259787695955) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (519575391908 : Int) * 274877906944 = (129893847977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082E2AtanPositive.lo) = q11EdgeS003G038082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (519575391910 : Int) * 549755813888 = (259787695955 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082E2AtanPositive.hi) = q11EdgeS003G038082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082E2 : EV := ⟨⟨((-89523952137 : Rat) / 549755813888), ((-2797623501 : Rat) / 17179869184)⟩, ⟨((-589114301439 : Rat) / 1099511627776), ((-1178228601317 : Rat) / 2199023255552)⟩, ⟨((129893847977 : Rat) / 274877906944), ((259787695955 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G038082E2AtU_exact : edge q11EdgeS003G038082E2U q11EdgeS003G038082Y = q11EdgeS003G038082E2 := by
  refine q11Edge082_exact q11EdgeS003G038082E2U q11EdgeS003G038082Y q11EdgeS003G038082E2LogArgument q11EdgeS003G038082E2AtanArgument q11EdgeS003G038082E2LogValue q11EdgeS003G038082E2AtanValue q11EdgeS003G038082E2
    q11EdgeS003G038082E2LogArgument_exact q11EdgeS003G038082E2AtanArgument_exact q11EdgeS003G038082E2LogValue_exact q11EdgeS003G038082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E2U = N3.frac (1408980840638596320281) (5289749399758814845000) := rfl
  have hBridge5 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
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
  have hInt17 : 0 < (5289749399758814845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5289749399758814844999 rfl
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (1408980840638596320281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408980840638596320281 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082E2LogValue.lo = N3.frac (-589114301439) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G038082E2LogValue.hi = N3.frac (-1178228601317) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-589114301439 : Int) * (1099511627776 : Int) = (-589114301439 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.lo) = N3.frac (-589114301439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1178228601317 : Int) * (2199023255552 : Int) = (-1178228601317 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.hi) = N3.frac (-1178228601317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082E2AtanValue.lo = N3.frac (129893847977) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G038082E2AtanValue.hi = N3.frac (259787695955) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-589114301439 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1688625929215 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1688625929215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1163228194611186690406108626944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1408980840638596320281 : Int) * (-1688625929215 : Int) * (1163228194611186690406108626944000 : Int) = (-475848316253896309065556674981883 : Int) * 5289749399758814845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.lo) - (1 : Rat))) = N3.frac (-475848316253896309065556674981883) (1163228194611186690406108626944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (129893847977 : Int) * (2271930067599974004699430912 : Int) = (559423061371532008197578125 : Int) * 1057949879951762969 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082E2AtanValue.lo) = N3.frac (559423061371532008197578125) (2271930067599974004699430912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1163228194611186690406108626944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1163228194611186690406108626944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-475848316253896309065556674981883 : Int) * 2271930067599974004699430912 + (559423061371532008197578125 : Int) * 1163228194611186690406108626944000) * (1163228194611186690406108626944000 : Int) = (-189423708831671920868396674981883 : Int) * 1163228194611186690406108626944000 * 2271930067599974004699430912 := rfl
  have hBridge57 : ((q11EdgeS003G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E2AtanValue.lo)) = N3.frac (-189423708831671920868396674981883) (1163228194611186690406108626944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1178228601317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3377251856869 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3377251856869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1408980840638596320281 : Int) * (-3377251856869 : Int) * (11632281946111866904061086269440000 : Int) = (-4758483160339543998418717893860189 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4758483160339543998418717893860189) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (259787695955 : Int) * (4543860135199948009398861824 : Int) = (1118846122747370787424609375 : Int) * 1057949879951762969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082E2AtanValue.hi) = N3.frac (1118846122747370787424609375) (4543860135199948009398861824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4758483160339543998418717893860189 : Int) * 4543860135199948009398861824 + (1118846122747370787424609375 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (-1894237086106274782611717893860189 : Int) * 11632281946111866904061086269440000 * 4543860135199948009398861824 := rfl
  have hBridge77 : ((q11EdgeS003G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E2AtanValue.hi)) = N3.frac (-1894237086106274782611717893860189) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1163228194611186690406108626944000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-179047904274 : Int) * 1163228194611186690406108626944000 ≤ (-189423708831671920868396674981883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 682936295772320037318696519073792 rfl
  have hInt80 : (-189423708831671920868396674981883 : Int) * 1099511627776 < ((-179047904274 : Int)+1) * 1163228194611186690406108626944000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480291898838866653087412107870207 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E2AtanValue.lo))) = N3.frac (-179047904274) 1099511627776 := root129_rdn_cert (-179047904274 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-179047904064 : Int)-1) * 11632281946111866904061086269440000 < (-1894237086106274782611717893860189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6091785239427451220459057720590335 rfl
  have hInt84 : (-1894237086106274782611717893860189 : Int) * 1099511627776 ≤ (-179047904064 : Int) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5540496706684415683602028548849664 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E2AtanValue.hi))) = N3.frac (-179047904064) 1099511627776 := root129_rup_cert (-179047904064 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082E2.g.lo = N3.frac (-89523952137) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-179047904274 : Int) * 549755813888 = (-89523952137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E2AtanValue.lo))) = q11EdgeS003G038082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082E2.g.hi = N3.frac (-2797623501) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-179047904064 : Int) * 17179869184 = (-2797623501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E2AtanValue.hi))) = q11EdgeS003G038082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082E2.l.lo = N3.frac (-589114301439) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-589114301439 : Int) * 1099511627776 = (-589114301439 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.lo) = q11EdgeS003G038082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082E2.l.hi = N3.frac (-1178228601317) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1178228601317 : Int) * 2199023255552 = (-1178228601317 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E2LogValue.hi) = q11EdgeS003G038082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082E2.a.lo = N3.frac (129893847977) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (129893847977 : Int) * 274877906944 = (129893847977 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G038082E2AtanValue.lo = q11EdgeS003G038082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082E2.a.hi = N3.frac (259787695955) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (259787695955 : Int) * 549755813888 = (259787695955 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G038082E2AtanValue.hi = q11EdgeS003G038082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082E2_exact : edge (q11EdgeS003G038082X - 2) q11EdgeS003G038082Y = q11EdgeS003G038082E2 := by
  rw [q11EdgeS003G038082E2U_exact]
  exact q11EdgeS003G038082E2AtU_exact

end Li2Lean.P0.Q11Data
end
