/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G008.Coordinates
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
def q11EdgeS002G008082P07U : Rat := ((797191504355724220747 : Rat) / 627888563083654155625)
def q11EdgeS002G008082P07LogArgument : Rat := ((644981740658811892665261650702060385238009 : Rat) / 394244047651255944135717251503331719140625)
def q11EdgeS002G008082P07AtanArgument : Rat := ((797191504355724220747 : Rat) / 97300801856250000000)
theorem q11EdgeS002G008082P07U_exact : q11EdgeS002G008082X - pinnedEdge 7 = q11EdgeS002G008082P07U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627888563083654155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (36 : Int) * 5023108504669233245000) * (627888563083654155625 : Int) = (797191504355724220747 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 7) = N3.frac (797191504355724220747) (627888563083654155625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P07U = N3.frac (797191504355724220747) (627888563083654155625) := rfl
  have hInt9 : (627888563083654155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627888563083654155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (797191504355724220747 : Int) * 627888563083654155625 = (797191504355724220747 : Int) * 627888563083654155625 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 7) = q11EdgeS002G008082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P07LogArgument_exact : q11EdgeS002G008082P07U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P07LogArgument := by
  have hBridge1 : q11EdgeS002G008082P07U = N3.frac (797191504355724220747) (627888563083654155625) := rfl
  have hInt2 : (627888563083654155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627888563083654155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (797191504355724220747 : Int) * (797191504355724220747 : Int) * (394244047651255944135717251503331719140625 : Int) = (635514294616942669219597588202060385238009 : Int) * 627888563083654155625 * 627888563083654155625 := rfl
  have hBridge6 : (q11EdgeS002G008082P07U * q11EdgeS002G008082P07U) = N3.frac (635514294616942669219597588202060385238009) (394244047651255944135717251503331719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07U ^ 2) = (q11EdgeS002G008082P07U * q11EdgeS002G008082P07U) := pow_two q11EdgeS002G008082P07U
  have hBridge8 : (q11EdgeS002G008082P07U ^ 2) = N3.frac (635514294616942669219597588202060385238009) (394244047651255944135717251503331719140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((635514294616942669219597588202060385238009 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 394244047651255944135717251503331719140625) * (394244047651255944135717251503331719140625 : Int) = (644981740658811892665261650702060385238009 : Int) * 394244047651255944135717251503331719140625 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P07U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (644981740658811892665261650702060385238009) (394244047651255944135717251503331719140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P07LogArgument = N3.frac (644981740658811892665261650702060385238009) (394244047651255944135717251503331719140625) := rfl
  have hInt23 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (644981740658811892665261650702060385238009 : Int) * 394244047651255944135717251503331719140625 = (644981740658811892665261650702060385238009 : Int) * 394244047651255944135717251503331719140625 := rfl
  have hBridge26 : ((q11EdgeS002G008082P07U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P07AtanArgument_exact : q11EdgeS002G008082P07U / q11EdgeS002G008082Y = q11EdgeS002G008082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P07U = N3.frac (797191504355724220747) (627888563083654155625) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (627888563083654155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97300801856250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (797191504355724220747 : Int) * 1004621700933846649 * (97300801856250000000 : Int) = (797191504355724220747 : Int) * 627888563083654155625 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P07U / q11EdgeS002G008082Y) = N3.frac (797191504355724220747) (97300801856250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P07AtanArgument = N3.frac (797191504355724220747) (97300801856250000000) := rfl
  have hInt10 : (97300801856250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (97300801856250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (797191504355724220747 : Int) * 97300801856250000000 = (797191504355724220747 : Int) * 97300801856250000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P07U / q11EdgeS002G008082Y) = q11EdgeS002G008082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P07LogK : Int := 1
def q11EdgeS002G008082P07LogDown : Rat := ((899398390137 : Rat) / 1099511627776)
def q11EdgeS002G008082P07LogUp : Rat := ((449699195069 : Rat) / 549755813888)
def q11EdgeS002G008082P07LogY : Rat := ((-200113237639 : Rat) / 1998910017913)
theorem q11EdgeS002G008082P07LogK_exact : logRed q11EdgeS002G008082P07LogArgument = q11EdgeS002G008082P07LogK := by
  have hBridge1 : q11EdgeS002G008082P07LogArgument = N3.frac (644981740658811892665261650702060385238009) (394244047651255944135717251503331719140625) := rfl
  have hInt2 : (394244047651255944135717251503331719140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-178994996438984448217301047054515337337236 : Int) * 644981740658811892665261650702060385238009 + (292835123472957375592873946185874269149605 : Int) * 394244047651255944135717251503331719140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P07LogArgument.num = (644981740658811892665261650702060385238009 : Int) ∧ q11EdgeS002G008082P07LogArgument.den = (394244047651255944135717251503331719140625 : Nat) := N3.canonical hInt2 (-178994996438984448217301047054515337337236) (292835123472957375592873946185874269149605) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 644981740658811892665261650702060385238009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (644981740658811892665261650702060385238009 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 644981740658811892665261650702060385238009 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 394244047651255944135717251503331719140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (394244047651255944135717251503331719140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 394244047651255944135717251503331719140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (644981740658811892665261650702060385238009 : Int) * 1 * (394244047651255944135717251503331719140625 : Int) = (644981740658811892665261650702060385238009 : Int) * 394244047651255944135717251503331719140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P07LogArgument / pow2z (0 : Int)) = N3.frac (644981740658811892665261650702060385238009) (394244047651255944135717251503331719140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (394244047651255944135717251503331719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394244047651255944135717251503331719140624 rfl
  have hInt41 : (4 : Int) * 394244047651255944135717251503331719140625 < (644981740658811892665261650702060385238009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357969031371411901452915946092854279151526 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G008082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 644981740658811892665261650702060385238009 : Int) - (Nat.log2 394244047651255944135717251503331719140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G008082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G008082P07LogDown_exact : rdn (q11EdgeS002G008082P07LogArgument / pow2z q11EdgeS002G008082P07LogK) = q11EdgeS002G008082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogArgument = N3.frac (644981740658811892665261650702060385238009) (394244047651255944135717251503331719140625) := rfl
  have hInt10 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788488095302511888271434503006663438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644981740658811892665261650702060385238009 : Int) * 1 * (788488095302511888271434503006663438281250 : Int) = (644981740658811892665261650702060385238009 : Int) * 394244047651255944135717251503331719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P07LogArgument / pow2z q11EdgeS002G008082P07LogK) = N3.frac (644981740658811892665261650702060385238009) (788488095302511888271434503006663438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788488095302511888271434503006663438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899398390137 : Int) * 788488095302511888271434503006663438281250 ≤ (644981740658811892665261650702060385238009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299522418937028964541364796155408543306734 rfl
  have hInt18 : (644981740658811892665261650702060385238009 : Int) * 1099511627776 < ((899398390137 : Int)+1) * 788488095302511888271434503006663438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488965676365482923730069706851254894974515 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P07LogArgument / pow2z q11EdgeS002G008082P07LogK)) = N3.frac (899398390137) 1099511627776 := root129_rdn_cert (899398390137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P07LogDown = N3.frac (899398390137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899398390137 : Int) * 1099511627776 = (899398390137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P07LogArgument / pow2z q11EdgeS002G008082P07LogK)) = q11EdgeS002G008082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P07LogUp_exact : rup (q11EdgeS002G008082P07LogArgument / pow2z q11EdgeS002G008082P07LogK) = q11EdgeS002G008082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogArgument = N3.frac (644981740658811892665261650702060385238009) (394244047651255944135717251503331719140625) := rfl
  have hInt10 : (394244047651255944135717251503331719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788488095302511888271434503006663438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644981740658811892665261650702060385238009 : Int) * 1 * (788488095302511888271434503006663438281250 : Int) = (644981740658811892665261650702060385238009 : Int) * 394244047651255944135717251503331719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P07LogArgument / pow2z q11EdgeS002G008082P07LogK) = N3.frac (644981740658811892665261650702060385238009) (788488095302511888271434503006663438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788488095302511888271434503006663438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899398390138 : Int)-1) * 788488095302511888271434503006663438281250 < (644981740658811892665261650702060385238009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299522418937028964541364796155408543306733 rfl
  have hInt18 : (644981740658811892665261650702060385238009 : Int) * 1099511627776 ≤ (899398390138 : Int) * 788488095302511888271434503006663438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488965676365482923730069706851254894974516 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P07LogArgument / pow2z q11EdgeS002G008082P07LogK)) = N3.frac (899398390138) 1099511627776 := root129_rup_cert (899398390138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P07LogUp = N3.frac (449699195069) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899398390138 : Int) * 549755813888 = (449699195069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P07LogArgument / pow2z q11EdgeS002G008082P07LogK)) = q11EdgeS002G008082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P07LogY_exact : logCoordinate q11EdgeS002G008082P07LogDown = q11EdgeS002G008082P07LogY := by
  have hBridge1 : q11EdgeS002G008082P07LogDown = N3.frac (899398390137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((899398390137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-200113237639 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P07LogDown - (1 : Rat)) = N3.frac (-200113237639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((899398390137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1998910017913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P07LogDown + (1 : Rat)) = N3.frac (1998910017913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-200113237639 : Int) * 1099511627776 * (1998910017913 : Int) = (-200113237639 : Int) * 1099511627776 * (1998910017913 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P07LogDown - (1 : Rat)) / (q11EdgeS002G008082P07LogDown + (1 : Rat))) = N3.frac (-200113237639) (1998910017913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P07LogDown = ((q11EdgeS002G008082P07LogDown - (1 : Rat)) / (q11EdgeS002G008082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P07LogDown = N3.frac (-200113237639) (1998910017913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt23 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-200113237639 : Int) * 1998910017913 = (-200113237639 : Int) * 1998910017913 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P07LogDown = q11EdgeS002G008082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P07LogH0 : Rat := ((505818667807427244703978117347458340654412003183628725623720590417325389724418879516339284859505608598261128211208543446879476 : Rat) / 504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255)
def q11EdgeS002G008082P07LogH1 : Rat := ((42310910721433165982283712490256958562026139772940629111513020652226658634981258434485409722230096901 : Rat) / 126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895)
def q11EdgeS002G008082P07LogH2 : Rat := ((6360874847042787472744128929586663946971434021259828551490830605058601766816 : Rat) / 31576549141573049631678267099901387128379128899085887741742402635279563279455)
def q11EdgeS002G008082P07LogH3 : Rat := ((1592971301736847581022828795921571530218383518378895 : Rat) / 11063848309890099431322152924855618828570795724116373)
def q11EdgeS002G008082P07LogH4 : Rat := ((44312461627747715766280148 : Rat) / 395568484711582048106681331)
def q11EdgeS002G008082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P07LogP1 : Rat := ((40045307878362886294321 : Rat) / 3995641259712949980875569)
def q11EdgeS002G008082P07LogP2 : Rat := ((1603626683072872649645713622384282027436851041 : Rat) / 15965149076320489799887666558233216202843861073761)
def q11EdgeS002G008082P07LogP3 : Rat := ((64217724245611050509442821084427491766639364761242520722105761238161 : Rat) / 63791008366814241680158115353336135612887129089062399478267480071271845009)
def q11EdgeS002G008082P07LogP4 : Rat := ((2571618538663303539870864145930428403724147590425313200911332818528137740255919046022783681 : Rat) / 254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121)
def q11EdgeS002G008082P07LogP5 : Rat := ((102981256126477641956598714571987265760362287777796971330065916065079295141148260983856961197036512341335081775601 : Rat) / 1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849)
def q11EdgeS002G008082P07LogP6 : Rat := ((4123916107285341366255705088714363391113376025346895044506551299647271357264034424829641152122111796166822443556730024783981347762661921 : Rat) / 4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081)
theorem q11EdgeS002G008082P07LogH6_exact : hsum (q11EdgeS002G008082P07LogY ^ 2) 6 0 = q11EdgeS002G008082P07LogH6 := by
  have hBridge1 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt2 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge6 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge8 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P07LogH5_exact : hsum (q11EdgeS002G008082P07LogY ^ 2) 5 1 = q11EdgeS002G008082P07LogH5 := by
  have hBridge1 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt2 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge6 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge8 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40045307878362886294321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3995641259712949980875569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH6)) = q11EdgeS002G008082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 5 0 q11EdgeS002G008082P07LogH6 q11EdgeS002G008082P07LogH5 q11EdgeS002G008082P07LogH6_exact hBridge32
theorem q11EdgeS002G008082P07LogH4_exact : hsum (q11EdgeS002G008082P07LogY ^ 2) 4 2 = q11EdgeS002G008082P07LogH4 := by
  have hBridge1 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt2 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge6 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge8 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogH4 = N3.frac (44312461627747715766280148) (395568484711582048106681331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43952053856842449789631259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40045307878362886294321 : Int) * (1 : Int) * (43952053856842449789631259 : Int) = (40045307878362886294321 : Int) * 3995641259712949980875569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH5) = N3.frac (40045307878362886294321) (43952053856842449789631259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43952053856842449789631259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395568484711582048106681331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43952053856842449789631259 + (40045307878362886294321 : Int) * 9) * (395568484711582048106681331 : Int) = (44312461627747715766280148 : Int) * 9 * 43952053856842449789631259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH5)) = N3.frac (44312461627747715766280148) (395568484711582048106681331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395568484711582048106681331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395568484711582048106681331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44312461627747715766280148 : Int) * 395568484711582048106681331 = (44312461627747715766280148 : Int) * 395568484711582048106681331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH5)) = q11EdgeS002G008082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 4 1 q11EdgeS002G008082P07LogH5 q11EdgeS002G008082P07LogH4 q11EdgeS002G008082P07LogH5_exact hBridge32
theorem q11EdgeS002G008082P07LogH3_exact : hsum (q11EdgeS002G008082P07LogY ^ 2) 3 3 = q11EdgeS002G008082P07LogH3 := by
  have hBridge1 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt2 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge6 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge8 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogH3 = N3.frac (1592971301736847581022828795921571530218383518378895) (11063848309890099431322152924855618828570795724116373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P07LogH4 = N3.frac (44312461627747715766280148) (395568484711582048106681331) := rfl
  have hInt19 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395568484711582048106681331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1580549758555728490188878989265088404081542246302339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40045307878362886294321 : Int) * (44312461627747715766280148 : Int) * (1580549758555728490188878989265088404081542246302339 : Int) = (1774506168731298690564258093783303733834467439508 : Int) * 3995641259712949980875569 * 395568484711582048106681331 := rfl
  have hBridge23 : ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH4) = N3.frac (1774506168731298690564258093783303733834467439508) (1580549758555728490188878989265088404081542246302339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1580549758555728490188878989265088404081542246302339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11063848309890099431322152924855618828570795724116373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1580549758555728490188878989265088404081542246302339 + (1774506168731298690564258093783303733834467439508 : Int) * 7) * (11063848309890099431322152924855618828570795724116373 : Int) = (1592971301736847581022828795921571530218383518378895 : Int) * 7 * 1580549758555728490188878989265088404081542246302339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH4)) = N3.frac (1592971301736847581022828795921571530218383518378895) (11063848309890099431322152924855618828570795724116373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11063848309890099431322152924855618828570795724116373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11063848309890099431322152924855618828570795724116373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1592971301736847581022828795921571530218383518378895 : Int) * 11063848309890099431322152924855618828570795724116373 = (1592971301736847581022828795921571530218383518378895 : Int) * 11063848309890099431322152924855618828570795724116373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH4)) = q11EdgeS002G008082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 3 2 q11EdgeS002G008082P07LogH4 q11EdgeS002G008082P07LogH3 q11EdgeS002G008082P07LogH4_exact hBridge32
theorem q11EdgeS002G008082P07LogH2_exact : hsum (q11EdgeS002G008082P07LogY ^ 2) 2 4 = q11EdgeS002G008082P07LogH2 := by
  have hBridge1 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt2 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge6 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge8 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogH2 = N3.frac (6360874847042787472744128929586663946971434021259828551490830605058601766816) (31576549141573049631678267099901387128379128899085887741742402635279563279455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P07LogH3 = N3.frac (1592971301736847581022828795921571530218383518378895) (11063848309890099431322152924855618828570795724116373) := rfl
  have hInt19 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11063848309890099431322152924855618828570795724116373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6315309828314609926335653419980277425675825779817177548348480527055912655891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40045307878362886294321 : Int) * (1592971301736847581022828795921571530218383518378895 : Int) * (6315309828314609926335653419980277425675825779817177548348480527055912655891 : Int) = (9113003745635509281695101921277304259121648288530200628470015600537822185 : Int) * 3995641259712949980875569 * 11063848309890099431322152924855618828570795724116373 := rfl
  have hBridge23 : ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH3) = N3.frac (9113003745635509281695101921277304259121648288530200628470015600537822185) (6315309828314609926335653419980277425675825779817177548348480527055912655891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6315309828314609926335653419980277425675825779817177548348480527055912655891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31576549141573049631678267099901387128379128899085887741742402635279563279455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6315309828314609926335653419980277425675825779817177548348480527055912655891 + (9113003745635509281695101921277304259121648288530200628470015600537822185 : Int) * 5) * (31576549141573049631678267099901387128379128899085887741742402635279563279455 : Int) = (6360874847042787472744128929586663946971434021259828551490830605058601766816 : Int) * 5 * 6315309828314609926335653419980277425675825779817177548348480527055912655891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH3)) = N3.frac (6360874847042787472744128929586663946971434021259828551490830605058601766816) (31576549141573049631678267099901387128379128899085887741742402635279563279455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31576549141573049631678267099901387128379128899085887741742402635279563279455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31576549141573049631678267099901387128379128899085887741742402635279563279455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6360874847042787472744128929586663946971434021259828551490830605058601766816 : Int) * 31576549141573049631678267099901387128379128899085887741742402635279563279455 = (6360874847042787472744128929586663946971434021259828551490830605058601766816 : Int) * 31576549141573049631678267099901387128379128899085887741742402635279563279455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH3)) = q11EdgeS002G008082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 2 3 q11EdgeS002G008082P07LogH3 q11EdgeS002G008082P07LogH2 q11EdgeS002G008082P07LogH3_exact hBridge32
theorem q11EdgeS002G008082P07LogH1_exact : hsum (q11EdgeS002G008082P07LogY ^ 2) 1 5 = q11EdgeS002G008082P07LogH1 := by
  have hBridge1 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt2 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge6 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge8 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogH1 = N3.frac (42310910721433165982283712490256958562026139772940629111513020652226658634981258434485409722230096901) (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P07LogH2 = N3.frac (6360874847042787472744128929586663946971434021259828551490830605058601766816) (31576549141573049631678267099901387128379128899085887741742402635279563279455) := rfl
  have hInt19 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31576549141573049631678267099901387128379128899085887741742402635279563279455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40045307878362886294321 : Int) * (6360874847042787472744128929586663946971434021259828551490830605058601766816 : Int) * (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 : Int) = (254723191625562856487243191333539018775660497870450627120763414188467032642621534048653521587051936 : Int) * 3995641259712949980875569 * 31576549141573049631678267099901387128379128899085887741742402635279563279455 := rfl
  have hBridge23 : ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH2) = N3.frac (254723191625562856487243191333539018775660497870450627120763414188467032642621534048653521587051936) (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 + (254723191625562856487243191333539018775660497870450627120763414188467032642621534048653521587051936 : Int) * 3) * (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 : Int) = (42310910721433165982283712490256958562026139772940629111513020652226658634981258434485409722230096901 : Int) * 3 * 126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH2)) = N3.frac (42310910721433165982283712490256958562026139772940629111513020652226658634981258434485409722230096901) (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42310910721433165982283712490256958562026139772940629111513020652226658634981258434485409722230096901 : Int) * 126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 = (42310910721433165982283712490256958562026139772940629111513020652226658634981258434485409722230096901 : Int) * 126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH2)) = q11EdgeS002G008082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 1 4 q11EdgeS002G008082P07LogH2 q11EdgeS002G008082P07LogH1 q11EdgeS002G008082P07LogH2_exact hBridge32
theorem q11EdgeS002G008082P07LogH0_exact : hsum (q11EdgeS002G008082P07LogY ^ 2) 0 6 = q11EdgeS002G008082P07LogH0 := by
  have hBridge1 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt2 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge6 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge8 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P07LogH0 = N3.frac (505818667807427244703978117347458340654412003183628725623720590417325389724418879516339284859505608598261128211208543446879476) (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P07LogH1 = N3.frac (42310910721433165982283712490256958562026139772940629111513020652226658634981258434485409722230096901) (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895) := rfl
  have hInt19 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40045307878362886294321 : Int) * (42310910721433165982283712490256958562026139772940629111513020652226658634981258434485409722230096901 : Int) * (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 : Int) = (1694353446453716274761875110530751833310688857200926224877287323671608326019059389398268729880254327246960151878500635999221 : Int) * 3995641259712949980875569 * 126168562589422809377389407896770258629751437825210535453176771714114574807015910701310268601929134895 := rfl
  have hBridge23 : ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH1) = N3.frac (1694353446453716274761875110530751833310688857200926224877287323671608326019059389398268729880254327246960151878500635999221) (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 + (1694353446453716274761875110530751833310688857200926224877287323671608326019059389398268729880254327246960151878500635999221 : Int) * 1) * (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 : Int) = (505818667807427244703978117347458340654412003183628725623720590417325389724418879516339284859505608598261128211208543446879476 : Int) * 1 * 504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH1)) = N3.frac (505818667807427244703978117347458340654412003183628725623720590417325389724418879516339284859505608598261128211208543446879476) (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (505818667807427244703978117347458340654412003183628725623720590417325389724418879516339284859505608598261128211208543446879476 : Int) * 504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 = (505818667807427244703978117347458340654412003183628725623720590417325389724418879516339284859505608598261128211208543446879476 : Int) * 504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P07LogY ^ 2) * q11EdgeS002G008082P07LogH1)) = q11EdgeS002G008082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 0 5 q11EdgeS002G008082P07LogH1 q11EdgeS002G008082P07LogH0 q11EdgeS002G008082P07LogH1_exact hBridge32
theorem q11EdgeS002G008082P07LogP0_exact : (q11EdgeS002G008082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P07LogP0 := by
  have hBridge1 : q11EdgeS002G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P07LogP1_exact : (q11EdgeS002G008082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P07LogP1 := by
  have hBridge1 : q11EdgeS002G008082P07LogP1 = N3.frac (40045307878362886294321) (3995641259712949980875569) := rfl
  have hBridge2 : q11EdgeS002G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt4 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge8 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge10 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40045307878362886294321 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1 * 3995641259712949980875569 := rfl
  have hBridge15 : (q11EdgeS002G008082P07LogP0 * (q11EdgeS002G008082P07LogY ^ 2)) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40045307878362886294321 : Int) * 3995641259712949980875569 = (40045307878362886294321 : Int) * 3995641259712949980875569 := rfl
  have hBridge19 : (q11EdgeS002G008082P07LogP0 * (q11EdgeS002G008082P07LogY ^ 2)) = q11EdgeS002G008082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 0 q11EdgeS002G008082P07LogP0 q11EdgeS002G008082P07LogP1 q11EdgeS002G008082P07LogP0_exact hBridge19
theorem q11EdgeS002G008082P07LogP2_exact : (q11EdgeS002G008082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P07LogP2 := by
  have hBridge1 : q11EdgeS002G008082P07LogP2 = N3.frac (1603626683072872649645713622384282027436851041) (15965149076320489799887666558233216202843861073761) := rfl
  have hBridge2 : q11EdgeS002G008082P07LogP1 = N3.frac (40045307878362886294321) (3995641259712949980875569) := rfl
  have hBridge3 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt4 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge8 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge10 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge9.trans hBridge8
  have hInt11 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15965149076320489799887666558233216202843861073761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40045307878362886294321 : Int) * (40045307878362886294321 : Int) * (15965149076320489799887666558233216202843861073761 : Int) = (1603626683072872649645713622384282027436851041 : Int) * 3995641259712949980875569 * 3995641259712949980875569 := rfl
  have hBridge15 : (q11EdgeS002G008082P07LogP1 * (q11EdgeS002G008082P07LogY ^ 2)) = N3.frac (1603626683072872649645713622384282027436851041) (15965149076320489799887666558233216202843861073761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15965149076320489799887666558233216202843861073761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15965149076320489799887666558233216202843861073761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603626683072872649645713622384282027436851041 : Int) * 15965149076320489799887666558233216202843861073761 = (1603626683072872649645713622384282027436851041 : Int) * 15965149076320489799887666558233216202843861073761 := rfl
  have hBridge19 : (q11EdgeS002G008082P07LogP1 * (q11EdgeS002G008082P07LogY ^ 2)) = q11EdgeS002G008082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 1 q11EdgeS002G008082P07LogP1 q11EdgeS002G008082P07LogP2 q11EdgeS002G008082P07LogP1_exact hBridge19
theorem q11EdgeS002G008082P07LogP3_exact : (q11EdgeS002G008082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P07LogP3 := by
  have hBridge1 : q11EdgeS002G008082P07LogP3 = N3.frac (64217724245611050509442821084427491766639364761242520722105761238161) (63791008366814241680158115353336135612887129089062399478267480071271845009) := rfl
  have hBridge2 : q11EdgeS002G008082P07LogP2 = N3.frac (1603626683072872649645713622384282027436851041) (15965149076320489799887666558233216202843861073761) := rfl
  have hBridge3 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt4 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge8 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge10 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge9.trans hBridge8
  have hInt11 : (15965149076320489799887666558233216202843861073761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63791008366814241680158115353336135612887129089062399478267480071271845009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1603626683072872649645713622384282027436851041 : Int) * (40045307878362886294321 : Int) * (63791008366814241680158115353336135612887129089062399478267480071271845009 : Int) = (64217724245611050509442821084427491766639364761242520722105761238161 : Int) * 15965149076320489799887666558233216202843861073761 * 3995641259712949980875569 := rfl
  have hBridge15 : (q11EdgeS002G008082P07LogP2 * (q11EdgeS002G008082P07LogY ^ 2)) = N3.frac (64217724245611050509442821084427491766639364761242520722105761238161) (63791008366814241680158115353336135612887129089062399478267480071271845009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63791008366814241680158115353336135612887129089062399478267480071271845009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63791008366814241680158115353336135612887129089062399478267480071271845009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64217724245611050509442821084427491766639364761242520722105761238161 : Int) * 63791008366814241680158115353336135612887129089062399478267480071271845009 = (64217724245611050509442821084427491766639364761242520722105761238161 : Int) * 63791008366814241680158115353336135612887129089062399478267480071271845009 := rfl
  have hBridge19 : (q11EdgeS002G008082P07LogP2 * (q11EdgeS002G008082P07LogY ^ 2)) = q11EdgeS002G008082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 2 q11EdgeS002G008082P07LogP2 q11EdgeS002G008082P07LogP3 q11EdgeS002G008082P07LogP2_exact hBridge19
theorem q11EdgeS002G008082P07LogP4_exact : (q11EdgeS002G008082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P07LogP4 := by
  have hBridge1 : q11EdgeS002G008082P07LogP4 = N3.frac (2571618538663303539870864145930428403724147590425313200911332818528137740255919046022783681) (254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121) := rfl
  have hBridge2 : q11EdgeS002G008082P07LogP3 = N3.frac (64217724245611050509442821084427491766639364761242520722105761238161) (63791008366814241680158115353336135612887129089062399478267480071271845009) := rfl
  have hBridge3 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt4 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge8 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge10 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge9.trans hBridge8
  have hInt11 : (63791008366814241680158115353336135612887129089062399478267480071271845009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64217724245611050509442821084427491766639364761242520722105761238161 : Int) * (40045307878362886294321 : Int) * (254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121 : Int) = (2571618538663303539870864145930428403724147590425313200911332818528137740255919046022783681 : Int) * 63791008366814241680158115353336135612887129089062399478267480071271845009 * 3995641259712949980875569 := rfl
  have hBridge15 : (q11EdgeS002G008082P07LogP3 * (q11EdgeS002G008082P07LogY ^ 2)) = N3.frac (2571618538663303539870864145930428403724147590425313200911332818528137740255919046022783681) (254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571618538663303539870864145930428403724147590425313200911332818528137740255919046022783681 : Int) * 254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121 = (2571618538663303539870864145930428403724147590425313200911332818528137740255919046022783681 : Int) * 254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121 := rfl
  have hBridge19 : (q11EdgeS002G008082P07LogP3 * (q11EdgeS002G008082P07LogY ^ 2)) = q11EdgeS002G008082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 3 q11EdgeS002G008082P07LogP3 q11EdgeS002G008082P07LogP4 q11EdgeS002G008082P07LogP3_exact hBridge19
theorem q11EdgeS002G008082P07LogP5_exact : (q11EdgeS002G008082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P07LogP5 := by
  have hBridge1 : q11EdgeS002G008082P07LogP5 = N3.frac (102981256126477641956598714571987265760362287777796971330065916065079295141148260983856961197036512341335081775601) (1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849) := rfl
  have hBridge2 : q11EdgeS002G008082P07LogP4 = N3.frac (2571618538663303539870864145930428403724147590425313200911332818528137740255919046022783681) (254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121) := rfl
  have hBridge3 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt4 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge8 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge10 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge9.trans hBridge8
  have hInt11 : (254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2571618538663303539870864145930428403724147590425313200911332818528137740255919046022783681 : Int) * (40045307878362886294321 : Int) * (1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849 : Int) = (102981256126477641956598714571987265760362287777796971330065916065079295141148260983856961197036512341335081775601 : Int) * 254885985029136988641190723023778300262124116818607142329650043866898130923264466063253067882685121 * 3995641259712949980875569 := rfl
  have hBridge15 : (q11EdgeS002G008082P07LogP4 * (q11EdgeS002G008082P07LogY ^ 2)) = N3.frac (102981256126477641956598714571987265760362287777796971330065916065079295141148260983856961197036512341335081775601) (1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102981256126477641956598714571987265760362287777796971330065916065079295141148260983856961197036512341335081775601 : Int) * 1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849 = (102981256126477641956598714571987265760362287777796971330065916065079295141148260983856961197036512341335081775601 : Int) * 1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849 := rfl
  have hBridge19 : (q11EdgeS002G008082P07LogP4 * (q11EdgeS002G008082P07LogY ^ 2)) = q11EdgeS002G008082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 4 q11EdgeS002G008082P07LogP4 q11EdgeS002G008082P07LogP5 q11EdgeS002G008082P07LogP4_exact hBridge19
theorem q11EdgeS002G008082P07LogP6_exact : (q11EdgeS002G008082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P07LogP6 := by
  have hBridge1 : q11EdgeS002G008082P07LogP6 = N3.frac (4123916107285341366255705088714363391113376025346895044506551299647271357264034424829641152122111796166822443556730024783981347762661921) (4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081) := rfl
  have hBridge2 : q11EdgeS002G008082P07LogP5 = N3.frac (102981256126477641956598714571987265760362287777796971330065916065079295141148260983856961197036512341335081775601) (1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849) := rfl
  have hBridge3 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hInt4 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge8 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge10 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge9.trans hBridge8
  have hInt11 : (1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102981256126477641956598714571987265760362287777796971330065916065079295141148260983856961197036512341335081775601 : Int) * (40045307878362886294321 : Int) * (4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081 : Int) = (4123916107285341366255705088714363391113376025346895044506551299647271357264034424829641152122111796166822443556730024783981347762661921 : Int) * 1018432958304997027129729782296823411759800635002884443229986470896270265451312767933214173999243139941442763756222308708849 * 3995641259712949980875569 := rfl
  have hBridge15 : (q11EdgeS002G008082P07LogP5 * (q11EdgeS002G008082P07LogY ^ 2)) = N3.frac (4123916107285341366255705088714363391113376025346895044506551299647271357264034424829641152122111796166822443556730024783981347762661921) (4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4123916107285341366255705088714363391113376025346895044506551299647271357264034424829641152122111796166822443556730024783981347762661921 : Int) * 4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081 = (4123916107285341366255705088714363391113376025346895044506551299647271357264034424829641152122111796166822443556730024783981347762661921 : Int) * 4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081 := rfl
  have hBridge19 : (q11EdgeS002G008082P07LogP5 * (q11EdgeS002G008082P07LogY ^ 2)) = q11EdgeS002G008082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07LogY ^ 2) 5 q11EdgeS002G008082P07LogP5 q11EdgeS002G008082P07LogP6 q11EdgeS002G008082P07LogP5_exact hBridge19
def q11EdgeS002G008082P07LogPositive : QI := ⟨((541236665319 : Rat) / 1099511627776), ((270618332661 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082P07LogPositive_exact : logPos q11EdgeS002G008082P07LogArgument q11EdgeS002G008082P07LogK = q11EdgeS002G008082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P07LogArgument q11EdgeS002G008082P07LogK q11EdgeS002G008082P07LogDown q11EdgeS002G008082P07LogUp q11EdgeS002G008082P07LogY q11EdgeS002G008082P07LogH0 q11EdgeS002G008082P07LogP6 q11EdgeS002G008082P07LogPositive
    q11EdgeS002G008082P07LogDown_exact q11EdgeS002G008082P07LogUp_exact q11EdgeS002G008082P07LogY_exact q11EdgeS002G008082P07LogH0_exact q11EdgeS002G008082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P07LogDown = N3.frac (899398390137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P07LogUp = N3.frac (449699195069) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082P07LogY = N3.frac (-200113237639) (1998910017913) := rfl
  have hBridge7 : q11EdgeS002G008082P07LogH0 = N3.frac (505818667807427244703978117347458340654412003183628725623720590417325389724418879516339284859505608598261128211208543446879476) (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255) := rfl
  have hBridge8 : q11EdgeS002G008082P07LogP6 = N3.frac (4123916107285341366255705088714363391113376025346895044506551299647271357264034424829641152122111796166822443556730024783981347762661921) (4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (899398390137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899398390136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1998910017913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998910017912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-200113237639 : Int) * 1 < (0 : Int) * 1998910017913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200113237638 rfl
  have hBridge16 : q11EdgeS002G008082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082P07LogY) = N3.frac (200113237639) (1998910017913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-200113237639) (1998910017913))
  have hInt18 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-200113237639 : Int) * (505818667807427244703978117347458340654412003183628725623720590417325389724418879516339284859505608598261128211208543446879476 : Int) * (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 : Int) = (-101221011273190087308650177205407759256028963966899519725086327005519621896710923957831312694441560581477150831905822238172448753779797164 : Int) * 1998910017913 * 504124314360973528429216242236927588821101314326427799398843303093653781398399820126941016129625354271014168059330042810880255 := rfl
  have hBridge22 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0) = N3.frac (-101221011273190087308650177205407759256028963966899519725086327005519621896710923957831312694441560581477150831905822238172448753779797164) (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-101221011273190087308650177205407759256028963966899519725086327005519621896710923957831312694441560581477150831905822238172448753779797164 : Int) * (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 : Int) = (-202442022546380174617300354410815518512057927933799039450172654011039243793421847915662625388883121162954301663811644476344897507559594328 : Int) * 1 * 1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) = N3.frac (-202442022546380174617300354410815518512057927933799039450172654011039243793421847915662625388883121162954301663811644476344897507559594328) (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8134150040707354262912431380715340893161913975908562749058163100991803299955321407892960343311882228619363210108940225994783080320057652945087160881677607180953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200113237639 : Int) * (4123916107285341366255705088714363391113376025346895044506551299647271357264034424829641152122111796166822443556730024783981347762661921 : Int) * (8134150040707354262912431380715340893161913975908562749058163100991803299955321407892960343311882228619363210108940225994783080320057652945087160881677607180953 : Int) = (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519 : Int) * 1998910017913 * 4069292748454964585618487454928623656405480196065453670719387815056910700752350043431727299037651080317732868602083811039844601889690530986918210081 := rfl
  have hBridge32 : ((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) = N3.frac (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519) (8134150040707354262912431380715340893161913975908562749058163100991803299955321407892960343311882228619363210108940225994783080320057652945087160881677607180953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1998910017913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-200113237639 : Int) * (-200113237639 : Int) * (3995641259712949980875569 : Int) = (40045307878362886294321 : Int) * 1998910017913 * 1998910017913 := rfl
  have hBridge37 : (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) = N3.frac (40045307878362886294321) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082P07LogY ^ 2) = (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogY) := pow_two q11EdgeS002G008082P07LogY
  have hBridge39 : (q11EdgeS002G008082P07LogY ^ 2) = N3.frac (40045307878362886294321) (3995641259712949980875569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3995641259712949980875569 - (40045307878362886294321 : Int) * 1) * (3995641259712949980875569 : Int) = (3955595951834587094581248 : Int) * 1 * 3995641259712949980875569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2)) = N3.frac (3955595951834587094581248) (3995641259712949980875569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8134150040707354262912431380715340893161913975908562749058163100991803299955321407892960343311882228619363210108940225994783080320057652945087160881677607180953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3995641259712949980875569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8052627571212101069849110514275800801538750374366537793294893703561641830692996506803295240932024048601067575213725562889680357530171745640833529311068449406976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3955595951834587094581248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519 : Int) * 3995641259712949980875569 * (8052627571212101069849110514275800801538750374366537793294893703561641830692996506803295240932024048601067575213725562889680357530171745640833529311068449406976 : Int) = (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519 : Int) * 8134150040707354262912431380715340893161913975908562749058163100991803299955321407892960343311882228619363210108940225994783080320057652945087160881677607180953 * (3955595951834587094581248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))) = N3.frac (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519) (8052627571212101069849110514275800801538750374366537793294893703561641830692996506803295240932024048601067575213725562889680357530171745640833529311068449406976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8052627571212101069849110514275800801538750374366537793294893703561641830692996506803295240932024048601067575213725562889680357530171745640833529311068449406976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519 : Int) * (4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488 : Int) = (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519 : Int) * 1 * 8052627571212101069849110514275800801538750374366537793294893703561641830692996506803295240932024048601067575213725562889680357530171745640833529311068449406976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2)))) = N3.frac (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519) (4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G008082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G008082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G008082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((449699195069 : Int) * 1099511627776 - (899398390137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G008082P07LogUp - q11EdgeS002G008082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899398390137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (899398390137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (899398390137 : Int) = (1 : Int) * 1099511627776 * (899398390137 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082P07LogUp - q11EdgeS002G008082P07LogDown) / q11EdgeS002G008082P07LogDown) = N3.frac (1) (899398390137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-202442022546380174617300354410815518512057927933799039450172654011039243793421847915662625388883121162954301663811644476344897507559594328 : Int) * 4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488 - (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519 : Int) * 1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815) * (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) = (-133463140811080770923823645625839533580447985261090048870499653012977354819156242561524173341100689484128691564404349918608635972467140547180401518634501378005859 : Int) * 1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 * 4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) = N3.frac (-133463140811080770923823645625839533580447985261090048870499653012977354819156242561524173341100689484128691564404349918608635972467140547180401518634501378005859) (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-133463140811080770923823645625839533580447985261090048870499653012977354819156242561524173341100689484128691564404349918608635972467140547180401518634501378005859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520) * (63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 : Int) = (31187390060274834184511535764711570751181227187268016640116520660835130689248588146206381604895216806786580231133468831229700555483492498123762106232911376771046447666472042509 : Int) * 664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) + ((q11EdgeS002G008082P07LogK : Rat) * L2.lo)) = N3.frac (31187390060274834184511535764711570751181227187268016640116520660835130689248588146206381604895216806786580231133468831229700555483492498123762106232911376771046447666472042509) (63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-202442022546380174617300354410815518512057927933799039450172654011039243793421847915662625388883121162954301663811644476344897507559594328 : Int) * 4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488 + (825250203980491336006764848057398978278472917351808495452130981718658709994095789723810661965705907012856468934986579827363219085373065968289244519 : Int) * 1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815) * (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) = (-133463140810808438356510083484957301180589043598258152807773556209478151595189085187226121730491831965680008615090107283860090401124110684882228406864965927314589 : Int) * 1007699142249672438860563453522367473760471526772627636025643037618415568491695570639479644485563838835851901732152208321875707393348007815 * 4026313785606050534924555257137900400769375187183268896647446851780820915346498253401647620466012024300533787606862781444840178765085872820416764655534224703488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) = N3.frac (-133463140810808438356510083484957301180589043598258152807773556209478151595189085187226121730491831965680008615090107283860090401124110684882228406864965927314589) (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899398390137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-133463140810808438356510083484957301180589043598258152807773556209478151595189085187226121730491831965680008615090107283860090401124110684882228406864965927314589 : Int) * 899398390137 + (1 : Int) * 664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520) * (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) = (-133463140810069787073707805939721046539605767343658410796888841692193299838143121651181905321150456327574715229375726717632634488772258276625154042873554314601629 : Int) * 664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 * 899398390137 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) + ((q11EdgeS002G008082P07LogUp - q11EdgeS002G008082P07LogDown) / q11EdgeS002G008082P07LogDown)) = N3.frac (-133463140810069787073707805939721046539605767343658410796888841692193299838143121651181905321150456327574715229375726717632634488772258276625154042873554314601629) (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-133463140810069787073707805939721046539605767343658410796888841692193299838143121651181905321150456327574715229375726717632634488772258276625154042873554314601629 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520) * (63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 : Int) = (31187390060371249117790590545742558050061305458643614750290485945818698341851732757649529595215651889066286060029563647913049169093761532461153588133811858225857426190504935411 : Int) * 664341774624998338262551617427753566126946905885239367946828730543835451032172211811271857376891984009588074955132358938398629496239169015368766168163147076075520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) + ((q11EdgeS002G008082P07LogUp - q11EdgeS002G008082P07LogDown) / q11EdgeS002G008082P07LogDown)) + ((q11EdgeS002G008082P07LogK : Rat) * L2.hi)) = N3.frac (31187390060371249117790590545742558050061305458643614750290485945818698341851732757649529595215651889066286060029563647913049169093761532461153588133811858225857426190504935411) (63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541236665319 : Int) * 63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 ≤ (31187390060274834184511535764711570751181227187268016640116520660835130689248588146206381604895216806786580231133468831229700555483492498123762106232911376771046447666472042509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36821932844079972937190379523682299695890828341163208992723020614279859704210564447857735384005109790261412309924535248979275355587634915292678848316755052665072198266057129984 rfl
  have hInt115 : (31187390060274834184511535764711570751181227187268016640116520660835130689248588146206381604895216806786580231133468831229700555483492498123762106232911376771046447666472042509 : Int) * 1099511627776 < ((541236665319 : Int)+1) * 63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26534635933481056331317732184744515921379346246586211931161250105614115652098583559656441688223511121297509022924238606077356638301140816306057549251294099334927801733942870015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) + ((q11EdgeS002G008082P07LogK : Rat) * L2.lo))) = N3.frac (541236665319) 1099511627776 := root129_rdn_cert (541236665319 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541236665322 : Int)-1) * 63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 < (31187390060371249117790590545742558050061305458643614750290485945818698341851732757649529595215651889066286060029563647913049169093761532461153588133811858225857426190504935411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16118135520525869938230248594844950439822623968630324173752678299994724455770951751714050393443716827124118705371943243965785381403029298711137137741976332019856209110353575935 rfl
  have hInt119 : (31187390060371249117790590545742558050061305458643614750290485945818698341851732757649529595215651889066286060029563647913049169093761532461153588133811858225857426190504935411 : Int) * 1099511627776 ≤ (541236665322 : Int) * 63356568777561029268508111708426815617270174587749420923884270719893975356309148007514177072228620911558921332848773855056631993888775731598736397568049152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47238433257035159330277863113581865177447550619119096750131592419899250900538196255800126678784904084434802627476830611090846612485746432887599259826072819980143790889646424064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) + ((q11EdgeS002G008082P07LogUp - q11EdgeS002G008082P07LogDown) / q11EdgeS002G008082P07LogDown)) + ((q11EdgeS002G008082P07LogK : Rat) * L2.hi))) = N3.frac (541236665322) 1099511627776 := root129_rup_cert (541236665322 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082P07LogPositive.lo = N3.frac (541236665319) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G008082P07LogPositive.hi = N3.frac (270618332661) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541236665319 : Int) * 1099511627776 = (541236665319 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) + ((q11EdgeS002G008082P07LogK : Rat) * L2.lo))) = q11EdgeS002G008082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541236665322 : Int) * 549755813888 = (270618332661 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082P07LogY * q11EdgeS002G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P07LogY) * q11EdgeS002G008082P07LogP6) / ((1 : Rat) - (q11EdgeS002G008082P07LogY ^ 2))))) + ((q11EdgeS002G008082P07LogUp - q11EdgeS002G008082P07LogDown) / q11EdgeS002G008082P07LogDown)) + ((q11EdgeS002G008082P07LogK : Rat) * L2.hi))) = q11EdgeS002G008082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082P07LogValue : QI := ⟨((541236665319 : Rat) / 1099511627776), ((270618332661 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082P07LogValue_exact : logI q11EdgeS002G008082P07LogArgument = q11EdgeS002G008082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P07LogArgument q11EdgeS002G008082P07LogK q11EdgeS002G008082P07LogPositive q11EdgeS002G008082P07LogValue q11EdgeS002G008082P07LogK_exact q11EdgeS002G008082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P07LogArgument = N3.frac (644981740658811892665261650702060385238009) (394244047651255944135717251503331719140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (394244047651255944135717251503331719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394244047651255944135717251503331719140624 rfl
  have hInt7 : (0 : Int) * 394244047651255944135717251503331719140625 < (644981740658811892665261650702060385238009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644981740658811892665261650702060385238008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P07LogPositive.lo = N3.frac (541236665319) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G008082P07LogPositive.hi = N3.frac (270618332661) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G008082P07LogValue.lo = N3.frac (541236665319) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G008082P07LogValue.hi = N3.frac (270618332661) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541236665319 : Int) * 1099511627776 = (541236665319 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G008082P07LogPositive.lo = q11EdgeS002G008082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270618332661 : Int) * 549755813888 = (270618332661 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G008082P07LogPositive.hi = q11EdgeS002G008082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P07AtanMagnitude : Rat := ((797191504355724220747 : Rat) / 97300801856250000000)
def q11EdgeS002G008082P07AtanReduced : Rat := ((97300801856250000000 : Rat) / 797191504355724220747)
def q11EdgeS002G008082P07AtanRatio : Rat := ((97300801856250000000 : Rat) / 797191504355724220747)
def q11EdgeS002G008082P07AtanDown : Rat := ((67100165047 : Rat) / 549755813888)
def q11EdgeS002G008082P07AtanUp : Rat := ((134200330095 : Rat) / 1099511627776)
def q11EdgeS002G008082P07AtanIndex : Nat := 0
theorem q11EdgeS002G008082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P07AtanArgument = q11EdgeS002G008082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P07AtanArgument = N3.frac (797191504355724220747) (97300801856250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (97300801856250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97300801856249999999 rfl
  have hInt5 : (0 : Int) * 97300801856250000000 ≤ (797191504355724220747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797191504355724220747 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P07AtanMagnitude = N3.frac (797191504355724220747) (97300801856250000000) := rfl
  have hInt8 : (97300801856250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97300801856250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (797191504355724220747 : Int) * 97300801856250000000 = (797191504355724220747 : Int) * 97300801856250000000 := rfl
  have hBridge11 : q11EdgeS002G008082P07AtanArgument = q11EdgeS002G008082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P07AtanMagnitude = q11EdgeS002G008082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P07AtanMagnitude = N3.frac (797191504355724220747) (97300801856250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (97300801856250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97300801856249999999 rfl
  have hInt5 : (1 : Int) * 97300801856250000000 < (797191504355724220747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699890702499474220746 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (97300801856250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 97300801856250000000 * (797191504355724220747 : Int) = (97300801856250000000 : Int) * 1 * (797191504355724220747 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P07AtanMagnitude) = N3.frac (97300801856250000000) (797191504355724220747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P07AtanReduced = N3.frac (97300801856250000000) (797191504355724220747) := rfl
  have hInt14 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (97300801856250000000 : Int) * 797191504355724220747 = (97300801856250000000 : Int) * 797191504355724220747 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P07AtanMagnitude) = q11EdgeS002G008082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P07AtanIndex_exact : atIdx q11EdgeS002G008082P07AtanReduced = q11EdgeS002G008082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P07AtanReduced = N3.frac (97300801856250000000) (797191504355724220747) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (797191504355724220747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797191504355724220746 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (97300801856250000000 : Int) * 8 < (1 : Int) * 797191504355724220747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18785089505724220746 rfl
  have hBridge13 : q11EdgeS002G008082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082P07AtanIndex]
theorem q11EdgeS002G008082P07AtanRatio_exact : (q11EdgeS002G008082P07AtanReduced - (q11EdgeS002G008082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P07AtanReduced * ((q11EdgeS002G008082P07AtanIndex : Rat) / 4)) = q11EdgeS002G008082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P07AtanReduced = N3.frac (97300801856250000000) (797191504355724220747) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((97300801856250000000 : Int) * 1 - (0 : Int) * 797191504355724220747) * (797191504355724220747 : Int) = (97300801856250000000 : Int) * 797191504355724220747 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082P07AtanReduced - ((q11EdgeS002G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (97300801856250000000) (797191504355724220747) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97300801856250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 797191504355724220747 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082P07AtanReduced * ((q11EdgeS002G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P07AtanReduced * ((q11EdgeS002G008082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (97300801856250000000 : Int) * 1 * (797191504355724220747 : Int) = (97300801856250000000 : Int) * 797191504355724220747 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P07AtanReduced - ((q11EdgeS002G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P07AtanReduced * ((q11EdgeS002G008082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (97300801856250000000) (797191504355724220747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P07AtanRatio = N3.frac (97300801856250000000) (797191504355724220747) := rfl
  have hInt35 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (797191504355724220747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (97300801856250000000 : Int) * 797191504355724220747 = (97300801856250000000 : Int) * 797191504355724220747 := rfl
  have hBridge38 : ((q11EdgeS002G008082P07AtanReduced - ((q11EdgeS002G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P07AtanReduced * ((q11EdgeS002G008082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P07AtanDown_exact : rdn q11EdgeS002G008082P07AtanRatio = q11EdgeS002G008082P07AtanDown := by
  have hBridge1 : q11EdgeS002G008082P07AtanRatio = N3.frac (97300801856250000000) (797191504355724220747) := rfl
  have hInt2 : 0 < (797191504355724220747 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (134200330094 : Int) * 797191504355724220747 ≤ (97300801856250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204850636521676739782 rfl
  have hInt4 : (97300801856250000000 : Int) * 1099511627776 < ((134200330094 : Int)+1) * 797191504355724220747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592340867834047480964 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P07AtanRatio) = N3.frac (134200330094) 1099511627776 := root129_rdn_cert (134200330094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134200330094 : Int) * 549755813888 = (67100165047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P07AtanRatio) = q11EdgeS002G008082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P07AtanUp_exact : rup q11EdgeS002G008082P07AtanRatio = q11EdgeS002G008082P07AtanUp := by
  have hBridge1 : q11EdgeS002G008082P07AtanRatio = N3.frac (97300801856250000000) (797191504355724220747) := rfl
  have hInt2 : 0 < (797191504355724220747 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((134200330095 : Int)-1) * 797191504355724220747 < (97300801856250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204850636521676739781 rfl
  have hInt4 : (97300801856250000000 : Int) * 1099511627776 ≤ (134200330095 : Int) * 797191504355724220747 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592340867834047480965 rfl
  have hBridge5 : (rup q11EdgeS002G008082P07AtanRatio) = N3.frac (134200330095) 1099511627776 := root129_rup_cert (134200330095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P07AtanUp = N3.frac (134200330095) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134200330095 : Int) * 1099511627776 = (134200330095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P07AtanRatio) = q11EdgeS002G008082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P07AtanH0 : Rat := ((8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G008082P07AtanH1 : Rat := ((9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G008082P07AtanH2 : Rat := ((18930392540846702724437273058634892167404857990398156243562180038095579637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G008082P07AtanH3 : Rat := ((8939538710715724114581864168523302121327873090975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G008082P07AtanH4 : Rat := ((3284024114596218465832103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G008082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P07AtanP1 : Rat := ((4502432149334640512209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G008082P07AtanP2 : Rat := ((20271895259362150602167241486693501878059681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G008082P07AtanP3 : Rat := ((91272832943696637518017646124472422041755493601350264108911145329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G008082P07AtanP4 : Rat := ((410949737406549635231367348697070320230090109870031098897897852549124236655165397821761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G008082P07AtanP5 : Rat := ((1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G008082P07AtanP6 : Rat := ((8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G008082P07AtanH6_exact : hsum (-q11EdgeS002G008082P07AtanDown ^ 2) 6 0 = q11EdgeS002G008082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge8 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (-4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P07AtanH5_exact : hsum (-q11EdgeS002G008082P07AtanDown ^ 2) 5 1 = q11EdgeS002G008082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge8 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (-4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4502432149334640512209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH6)) = q11EdgeS002G008082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P07AtanDown ^ 2) 5 0 q11EdgeS002G008082P07AtanH6 q11EdgeS002G008082P07AtanH5 q11EdgeS002G008082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0dd39f6062fa9c2 : q11EdgeS002G008082P07AtanH4 = N3.frac (3284024114596218465832103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanH4_exact : hsum (-q11EdgeS002G008082P07AtanDown ^ 2) 4 2 = q11EdgeS002G008082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge8 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (-4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P07AtanH4 = N3.frac (3284024114596218465832103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f0dd39f6062fa9c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4502432149334640512209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4502432149334640512209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH5) = N3.frac (-4502432149334640512209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4502432149334640512209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3284024114596218465832103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH5)) = N3.frac (3284024114596218465832103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3284024114596218465832103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3284024114596218465832103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH5)) = q11EdgeS002G008082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P07AtanDown ^ 2) 4 1 q11EdgeS002G008082P07AtanH5 q11EdgeS002G008082P07AtanH4 q11EdgeS002G008082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0373032254e11e6 : q11EdgeS002G008082P07AtanH3 = N3.frac (8939538710715724114581864168523302121327873090975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanH3_exact : hsum (-q11EdgeS002G008082P07AtanDown ^ 2) 3 3 = q11EdgeS002G008082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge8 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (-4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P07AtanH3 = N3.frac (8939538710715724114581864168523302121327873090975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0373032254e11e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P07AtanH4 = N3.frac (3284024114596218465832103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f0dd39f6062fa9c2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4502432149334640512209 : Int) * (3284024114596218465832103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-14786095752748241686205104844099866113315645527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH4) = N3.frac (-14786095752748241686205104844099866113315645527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-14786095752748241686205104844099866113315645527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8939538710715724114581864168523302121327873090975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH4)) = N3.frac (8939538710715724114581864168523302121327873090975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8939538710715724114581864168523302121327873090975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8939538710715724114581864168523302121327873090975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH4)) = q11EdgeS002G008082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P07AtanDown ^ 2) 3 2 q11EdgeS002G008082P07AtanH4 q11EdgeS002G008082P07AtanH3 q11EdgeS002G008082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f8ce33314189aee0 : q11EdgeS002G008082P07AtanH2 = N3.frac (18930392540846702724437273058634892167404857990398156243562180038095579637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanH2_exact : hsum (-q11EdgeS002G008082P07AtanDown ^ 2) 2 4 = q11EdgeS002G008082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge8 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (-4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P07AtanH2 = N3.frac (18930392540846702724437273058634892167404857990398156243562180038095579637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f8ce33314189aee0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P07AtanH3 = N3.frac (8939538710715724114581864168523302121327873090975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0373032254e11e6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4502432149334640512209 : Int) * (8939538710715724114581864168523302121327873090975 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-40249666491348018866374038319404477357923216091631057469667422055213775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH3) = N3.frac (-40249666491348018866374038319404477357923216091631057469667422055213775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-40249666491348018866374038319404477357923216091631057469667422055213775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18930392540846702724437273058634892167404857990398156243562180038095579637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH3)) = N3.frac (18930392540846702724437273058634892167404857990398156243562180038095579637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18930392540846702724437273058634892167404857990398156243562180038095579637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18930392540846702724437273058634892167404857990398156243562180038095579637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH3)) = q11EdgeS002G008082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P07AtanDown ^ 2) 2 3 q11EdgeS002G008082P07AtanH3 q11EdgeS002G008082P07AtanH2 q11EdgeS002G008082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a84790584d8fee45 : q11EdgeS002G008082P07AtanH1 = N3.frac (9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanH1_exact : hsum (-q11EdgeS002G008082P07AtanDown ^ 2) 1 5 = q11EdgeS002G008082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge8 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (-4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P07AtanH1 = N3.frac (9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a84790584d8fee45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P07AtanH2 = N3.frac (18930392540846702724437273058634892167404857990398156243562180038095579637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f8ce33314189aee0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4502432149334640512209 : Int) * (18930392540846702724437273058634892167404857990398156243562180038095579637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-85232807975432866283338639707343745385304698919968035833521179093242441779107529815624430288133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH2) = N3.frac (-85232807975432866283338639707343745385304698919968035833521179093242441779107529815624430288133) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-85232807975432866283338639707343745385304698919968035833521179093242441779107529815624430288133 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH2)) = N3.frac (9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH2)) = q11EdgeS002G008082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P07AtanDown ^ 2) 1 4 q11EdgeS002G008082P07AtanH2 q11EdgeS002G008082P07AtanH1 q11EdgeS002G008082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fcdddad1feae0130 : q11EdgeS002G008082P07AtanH0 = N3.frac (8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanH0_exact : hsum (-q11EdgeS002G008082P07AtanDown ^ 2) 0 6 = q11EdgeS002G008082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge8 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (-4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P07AtanH0 = N3.frac (8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fcdddad1feae0130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P07AtanH1 = N3.frac (9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a84790584d8fee45
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4502432149334640512209 : Int) * (9551739951745860669522325698674815209169866095306336453575982949948412961645266826733286547882747 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-43006061040824670906071387457206873441566028663657374715812406889711547894111341017978788763875011039846754860553958123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH1) = N3.frac (-43006061040824670906071387457206873441566028663657374715812406889711547894111341017978788763875011039846754860553958123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-43006061040824670906071387457206873441566028663657374715812406889711547894111341017978788763875011039846754860553958123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH1)) = N3.frac (8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P07AtanDown ^ 2)) * q11EdgeS002G008082P07AtanH1)) = q11EdgeS002G008082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P07AtanDown ^ 2) 0 5 q11EdgeS002G008082P07AtanH1 q11EdgeS002G008082P07AtanH0 q11EdgeS002G008082P07AtanH1_exact hBridge33
theorem q11EdgeS002G008082P07AtanP0_exact : (q11EdgeS002G008082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dec55add402b59fc : q11EdgeS002G008082P07AtanP1 = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanP1_exact : (q11EdgeS002G008082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P07AtanP1 = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dec55add402b59fc
  have hBridge2 : q11EdgeS002G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge10 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4502432149334640512209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P07AtanP0 * (q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4502432149334640512209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4502432149334640512209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P07AtanP0 * (q11EdgeS002G008082P07AtanDown ^ 2)) = q11EdgeS002G008082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07AtanDown ^ 2) 0 q11EdgeS002G008082P07AtanP0 q11EdgeS002G008082P07AtanP1 q11EdgeS002G008082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aea4bec9bbf3c2f8 : q11EdgeS002G008082P07AtanP2 = N3.frac (20271895259362150602167241486693501878059681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanP2_exact : (q11EdgeS002G008082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P07AtanP2 = N3.frac (20271895259362150602167241486693501878059681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aea4bec9bbf3c2f8
  have hBridge2 : q11EdgeS002G008082P07AtanP1 = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dec55add402b59fc
  have hBridge3 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge10 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4502432149334640512209 : Int) * (4502432149334640512209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20271895259362150602167241486693501878059681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P07AtanP1 * (q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (20271895259362150602167241486693501878059681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20271895259362150602167241486693501878059681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20271895259362150602167241486693501878059681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P07AtanP1 * (q11EdgeS002G008082P07AtanDown ^ 2)) = q11EdgeS002G008082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07AtanDown ^ 2) 1 q11EdgeS002G008082P07AtanP1 q11EdgeS002G008082P07AtanP2 q11EdgeS002G008082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18d68f8ee41f293d : q11EdgeS002G008082P07AtanP3 = N3.frac (91272832943696637518017646124472422041755493601350264108911145329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanP3_exact : (q11EdgeS002G008082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P07AtanP3 = N3.frac (91272832943696637518017646124472422041755493601350264108911145329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_18d68f8ee41f293d
  have hBridge2 : q11EdgeS002G008082P07AtanP2 = N3.frac (20271895259362150602167241486693501878059681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aea4bec9bbf3c2f8
  have hBridge3 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge10 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20271895259362150602167241486693501878059681 : Int) * (4502432149334640512209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (91272832943696637518017646124472422041755493601350264108911145329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P07AtanP2 * (q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (91272832943696637518017646124472422041755493601350264108911145329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91272832943696637518017646124472422041755493601350264108911145329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (91272832943696637518017646124472422041755493601350264108911145329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P07AtanP2 * (q11EdgeS002G008082P07AtanDown ^ 2)) = q11EdgeS002G008082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07AtanDown ^ 2) 2 q11EdgeS002G008082P07AtanP2 q11EdgeS002G008082P07AtanP3 q11EdgeS002G008082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e515d2d7ed91a0d6 : q11EdgeS002G008082P07AtanP4 = N3.frac (410949737406549635231367348697070320230090109870031098897897852549124236655165397821761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanP4_exact : (q11EdgeS002G008082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P07AtanP4 = N3.frac (410949737406549635231367348697070320230090109870031098897897852549124236655165397821761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e515d2d7ed91a0d6
  have hBridge2 : q11EdgeS002G008082P07AtanP3 = N3.frac (91272832943696637518017646124472422041755493601350264108911145329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_18d68f8ee41f293d
  have hBridge3 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge10 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91272832943696637518017646124472422041755493601350264108911145329 : Int) * (4502432149334640512209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (410949737406549635231367348697070320230090109870031098897897852549124236655165397821761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P07AtanP3 * (q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (410949737406549635231367348697070320230090109870031098897897852549124236655165397821761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410949737406549635231367348697070320230090109870031098897897852549124236655165397821761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (410949737406549635231367348697070320230090109870031098897897852549124236655165397821761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P07AtanP3 * (q11EdgeS002G008082P07AtanDown ^ 2)) = q11EdgeS002G008082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07AtanDown ^ 2) 3 q11EdgeS002G008082P07AtanP3 q11EdgeS002G008082P07AtanP4 q11EdgeS002G008082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5cf1d60a62d48552 : q11EdgeS002G008082P07AtanP5 = N3.frac (1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanP5_exact : (q11EdgeS002G008082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P07AtanP5 = N3.frac (1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5cf1d60a62d48552
  have hBridge2 : q11EdgeS002G008082P07AtanP4 = N3.frac (410949737406549635231367348697070320230090109870031098897897852549124236655165397821761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e515d2d7ed91a0d6
  have hBridge3 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge10 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410949737406549635231367348697070320230090109870031098897897852549124236655165397821761 : Int) * (4502432149334640512209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P07AtanP4 * (q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P07AtanP4 * (q11EdgeS002G008082P07AtanDown ^ 2)) = q11EdgeS002G008082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07AtanDown ^ 2) 4 q11EdgeS002G008082P07AtanP4 q11EdgeS002G008082P07AtanP5 q11EdgeS002G008082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c731c282bc6b9303 : q11EdgeS002G008082P07AtanP6 = N3.frac (8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanP6_exact : (q11EdgeS002G008082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P07AtanP6 = N3.frac (8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c731c282bc6b9303
  have hBridge2 : q11EdgeS002G008082P07AtanP5 = N3.frac (1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5cf1d60a62d48552
  have hBridge3 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67100165047 : Int) * (67100165047 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4502432149334640512209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P07AtanDown ^ 2) = (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanDown) := pow_two q11EdgeS002G008082P07AtanDown
  have hBridge10 : (q11EdgeS002G008082P07AtanDown ^ 2) = N3.frac (4502432149334640512209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1850273309459877391447813221207789553709108708585259240408826053189190237681701004953731979827076353926380049 : Int) * (4502432149334640512209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P07AtanP5 * (q11EdgeS002G008082P07AtanDown ^ 2)) = N3.frac (8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P07AtanP5 * (q11EdgeS002G008082P07AtanDown ^ 2)) = q11EdgeS002G008082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P07AtanDown ^ 2) 5 q11EdgeS002G008082P07AtanP5 q11EdgeS002G008082P07AtanP6 q11EdgeS002G008082P07AtanP5_exact hBridge19
def q11EdgeS002G008082P07AtanSeries : QI := ⟨((2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Rat) / (45045 * 2 ^ 507)), ((2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G008082P07AtanShifted : QI := ⟨((2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Rat) / (45045 * 2 ^ 507)), ((2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G008082P07AtanPositive : QI := ⟨((521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221 : Rat) / (859165191650390625 * 2 ^ 507)), ((521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G008082P07AtanValue : QI := ⟨((796784504795 : Rat) / 549755813888), ((1593569009593 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_18e66f4580ccc5fa : q11EdgeS002G008082P07AtanSeries.lo = N3.frac (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0c048dbb6202e94 : q11EdgeS002G008082P07AtanSeries.hi = N3.frac (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanSeries_exact : atser q11EdgeS002G008082P07AtanRatio = q11EdgeS002G008082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P07AtanRatio q11EdgeS002G008082P07AtanDown q11EdgeS002G008082P07AtanUp q11EdgeS002G008082P07AtanH0 q11EdgeS002G008082P07AtanP6 q11EdgeS002G008082P07AtanSeries
    q11EdgeS002G008082P07AtanDown_exact q11EdgeS002G008082P07AtanUp_exact q11EdgeS002G008082P07AtanH0_exact q11EdgeS002G008082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P07AtanDown = N3.frac (67100165047) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G008082P07AtanUp = N3.frac (134200330095) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082P07AtanH0 = N3.frac (8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fcdddad1feae0130
  have hBridge7 : q11EdgeS002G008082P07AtanP6 = N3.frac (8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c731c282bc6b9303
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (67100165047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67100165047 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67100165047 : Int) * (8694782833071615039208928545150640923972916951954760078368401138435819712153110084169248895919403881465431068269885558037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (583421363146927619101766481695637597476415306434188570535806370858546198102209718382116662798214525256182848905910845684084397332739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanH0) = N3.frac (583421363146927619101766481695637597476415306434188570535806370858546198102209718382116662798214525256182848905910845684084397332739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67100165047 : Int) * (8330730033567954200857186838321635308284190161544039165545851993185253926418656332829038000506954952671272398134671288874558518241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (558993360214409577167654225727497833656811886220338620367158824588964457709296633552800214268251546995636451450331938416575091453230860122327 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanP6) = N3.frac (558993360214409577167654225727497833656811886220338620367158824588964457709296633552800214268251546995636451450331938416575091453230860122327) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (558993360214409577167654225727497833656811886220338620367158824588964457709296633552800214268251546995636451450331938416575091453230860122327 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (558993360214409577167654225727497833656811886220338620367158824588964457709296633552800214268251546995636451450331938416575091453230860122327 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanP6) / (13 : Rat)) = N3.frac (558993360214409577167654225727497833656811886220338620367158824588964457709296633552800214268251546995636451450331938416575091453230860122327) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((583421363146927619101766481695637597476415306434188570535806370858546198102209718382116662798214525256182848905910845684084397332739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (558993360214409577167654225727497833656811886220338620367158824588964457709296633552800214268251546995636451450331938416575091453230860122327 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanH0) - ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanP6) / (13 : Rat))) = N3.frac (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((583421363146927619101766481695637597476415306434188570535806370858546198102209718382116662798214525256182848905910845684084397332739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (558993360214409577167654225727497833656811886220338620367158824588964457709296633552800214268251546995636451450331938416575091453230860122327 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2292267736276958872621275030985327160505266763901714512708778778086907820496977123802127174816361864937693757853072996308802162931722848910986458750222325263 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanH0) + ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanP6) / (13 : Rat))) = N3.frac (2292267736276958872621275030985327160505266763901714512708778778086907820496977123802127174816361864937693757853072996308802162931722848910986458750222325263) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((134200330095 : Int) * 549755813888 - (67100165047 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G008082P07AtanUp - q11EdgeS002G008082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2292267736276958872621275030985327160505266763901714512708778778086907820496977123802127174816361864937693757853072996308802162931722848910986458750222325263 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanH0) + ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P07AtanUp - q11EdgeS002G008082P07AtanDown)) = N3.frac (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082P07AtanSeries.lo = N3.frac (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18e66f4580ccc5fa
  have hBridge52 : q11EdgeS002G008082P07AtanSeries.hi = N3.frac (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0c048dbb6202e94
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanH0) - ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanP6) / (13 : Rat))) = q11EdgeS002G008082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanH0) + ((q11EdgeS002G008082P07AtanDown * q11EdgeS002G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P07AtanUp - q11EdgeS002G008082P07AtanDown)) = q11EdgeS002G008082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_edab007d3ac18ba5 : q11EdgeS002G008082P07AtanShifted.lo = N3.frac (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_610995189d4da68d : q11EdgeS002G008082P07AtanShifted.hi = N3.frac (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanShifted_exact : atanS q11EdgeS002G008082P07AtanReduced = q11EdgeS002G008082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P07AtanReduced q11EdgeS002G008082P07AtanRatio q11EdgeS002G008082P07AtanIndex q11EdgeS002G008082P07AtanSeries q11EdgeS002G008082P07AtanShifted
    q11EdgeS002G008082P07AtanIndex_exact q11EdgeS002G008082P07AtanRatio_exact q11EdgeS002G008082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P07AtanSeries.lo = N3.frac (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18e66f4580ccc5fa
  have hBridge5 : q11EdgeS002G008082P07AtanSeries.hi = N3.frac (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0c048dbb6202e94
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082P07AtanSeries.lo) = N3.frac (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082P07AtanSeries.hi) = N3.frac (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082P07AtanShifted.lo = N3.frac (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edab007d3ac18ba5
  have hBridge17 : q11EdgeS002G008082P07AtanShifted.hi = N3.frac (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_610995189d4da68d
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082P07AtanSeries.lo) = q11EdgeS002G008082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082P07AtanSeries.hi) = q11EdgeS002G008082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7ff67d9f3ae8a3ba : q11EdgeS002G008082P07AtanPositive.lo = N3.frac (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d0a75ce93a5e474 : q11EdgeS002G008082P07AtanPositive.hi = N3.frac (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P07AtanPositive_exact : atanP q11EdgeS002G008082P07AtanMagnitude = q11EdgeS002G008082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P07AtanMagnitude q11EdgeS002G008082P07AtanReduced q11EdgeS002G008082P07AtanShifted q11EdgeS002G008082P07AtanPositive
    q11EdgeS002G008082P07AtanReduced_exact q11EdgeS002G008082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P07AtanMagnitude = N3.frac (797191504355724220747) (97300801856250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97300801856250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97300801856249999999 rfl
  have hInt7 : (1 : Int) * 97300801856250000000 < (797191504355724220747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699890702499474220746 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P07AtanShifted.lo = N3.frac (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edab007d3ac18ba5
  have hBridge24 : q11EdgeS002G008082P07AtanShifted.hi = N3.frac (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_610995189d4da68d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2292267736294124297846981069811326189706442688735997423272297287057910106293647640156513935358148875241953400900057176498299692390746952190341139025078507023 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P07AtanShifted.hi) = N3.frac (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2292267736273085048634989172615555316720975203914472806337271831447763409842575600110201749145840959452814774632393235700251362598495983527215568889574599153 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P07AtanShifted.lo) = N3.frac (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P07AtanPositive.lo = N3.frac (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ff67d9f3ae8a3ba
  have hBridge46 : q11EdgeS002G008082P07AtanPositive.hi = N3.frac (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d0a75ce93a5e474
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P07AtanShifted.hi) = q11EdgeS002G008082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P07AtanShifted.lo) = q11EdgeS002G008082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P07AtanValue_exact : atanI q11EdgeS002G008082P07AtanArgument = q11EdgeS002G008082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P07AtanArgument q11EdgeS002G008082P07AtanMagnitude q11EdgeS002G008082P07AtanPositive q11EdgeS002G008082P07AtanValue
    q11EdgeS002G008082P07AtanMagnitude_exact q11EdgeS002G008082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P07AtanArgument = N3.frac (797191504355724220747) (97300801856250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97300801856250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97300801856249999999 rfl
  have hInt7 : (0 : Int) * 97300801856250000000 ≤ (797191504355724220747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797191504355724220747 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P07AtanPositive.lo = N3.frac (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ff67d9f3ae8a3ba
  have hBridge10 : q11EdgeS002G008082P07AtanPositive.hi = N3.frac (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d0a75ce93a5e474
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1593569009590 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 330034516361152402543900017667156707180637203106029569712974403181226791764940206354842382688228745444447896530425271101186428047503227833822333226937425742201263275114496 rfl
  have hInt13 : (521741670153337703180664420582893063262238146078050013939362794706021115323310288909578355363802088444919451453727622687278627460436060522666009695197079114545072503226221 : Int) * 1099511627776 < ((1593569009590 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29950542068246304816315143205888224000023541435010111542579453449364875371408830082454739647758443908241777997225957899326734357549036643929579676537774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P07AtanPositive.lo) = N3.frac (1593569009590) 1099511627776 := root129_rdn_cert (1593569009590 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1593569009593 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51289437115666087546255687665960129669192336389346213846883567341140848485960946130731308100799323970917645945504121323374371177315679162903733205288767210190240871350271 rfl
  have hInt17 : (521741670153738995014663288006001873071497631855970319332094434297755295824373215206554101675029867787512786473894190805635710053049806640033488878031970027349786657587347 : Int) * 1099511627776 ≤ (1593569009593 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 308695621313732619813959473207084801511468408151693467408670289289450818650388090306565814235187865381772028582147107677138791227736585314848179698186432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G008082P07AtanPositive.hi) = N3.frac (1593569009593) 1099511627776 := root129_rup_cert (1593569009593 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P07AtanValue.lo = N3.frac (796784504795) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G008082P07AtanValue.hi = N3.frac (1593569009593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1593569009590 : Int) * 549755813888 = (796784504795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P07AtanPositive.lo) = q11EdgeS002G008082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1593569009593 : Int) * 1099511627776 = (1593569009593 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P07AtanPositive.hi) = q11EdgeS002G008082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P07 : EV := ⟨⟨((-805447304143 : Rat) / 1099511627776), ((-201361826035 : Rat) / 274877906944)⟩, ⟨((541236665319 : Rat) / 2199023255552), ((270618332661 : Rat) / 1099511627776)⟩, ⟨((796784504795 : Rat) / 549755813888), ((1593569009593 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082P07AtU_exact : edge q11EdgeS002G008082P07U q11EdgeS002G008082Y = q11EdgeS002G008082P07 := by
  refine q11Edge082_exact q11EdgeS002G008082P07U q11EdgeS002G008082Y q11EdgeS002G008082P07LogArgument q11EdgeS002G008082P07AtanArgument q11EdgeS002G008082P07LogValue q11EdgeS002G008082P07AtanValue q11EdgeS002G008082P07
    q11EdgeS002G008082P07LogArgument_exact q11EdgeS002G008082P07AtanArgument_exact q11EdgeS002G008082P07LogValue_exact q11EdgeS002G008082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P07U = N3.frac (797191504355724220747) (627888563083654155625) := rfl
  have hBridge5 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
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
  have hInt17 : 0 < (627888563083654155625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627888563083654155624 rfl
  have hInt18 : (0 : Int) * 627888563083654155625 ≤ (797191504355724220747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 797191504355724220747 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P07LogValue.lo = N3.frac (541236665319) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G008082P07LogValue.hi = N3.frac (270618332661) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541236665319 : Int) * (2199023255552 : Int) = (541236665319 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.lo) = N3.frac (541236665319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (270618332661 : Int) * (1099511627776 : Int) = (270618332661 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.hi) = N3.frac (270618332661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P07AtanValue.lo = N3.frac (796784504795) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G008082P07AtanValue.hi = N3.frac (1593569009593) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541236665319 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657786590233 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1657786590233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627888563083654155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (797191504355724220747 : Int) * (-1657786590233 : Int) * (1380741552116084485418941153280000 : Int) = (-1321573385768591823407460126164051 : Int) * 627888563083654155625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1321573385768591823407460126164051) (1380741552116084485418941153280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (796784504795 : Int) * (4314817350362764016934191104 : Int) = (969097140289857162821484375 : Int) * 1004621700933846649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P07AtanValue.lo) = N3.frac (969097140289857162821484375) (4314817350362764016934191104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380741552116084485418941153280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1321573385768591823407460126164051 : Int) * 4314817350362764016934191104 + (969097140289857162821484375 : Int) * 1380741552116084485418941153280000) * (1380741552116084485418941153280000 : Int) = (-1011462300875837531304585126164051 : Int) * 1380741552116084485418941153280000 * 4314817350362764016934191104 := rfl
  have hBridge57 : ((q11EdgeS002G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P07AtanValue.lo)) = N3.frac (-1011462300875837531304585126164051) (1380741552116084485418941153280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((270618332661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828893295115 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.hi) - (1 : Rat)) = N3.frac (-828893295115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627888563083654155625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138074155211608448541894115328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (797191504355724220747 : Int) * (-828893295115 : Int) * (138074155211608448541894115328000 : Int) = (-132157338576620024889439295350181 : Int) * 627888563083654155625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.hi) - (1 : Rat))) = N3.frac (-132157338576620024889439295350181) (138074155211608448541894115328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1593569009593 : Int) * (8629634700725528033868382208 : Int) = (1938194280583363105712578125 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P07AtanValue.hi) = N3.frac (1938194280583363105712578125) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138074155211608448541894115328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138074155211608448541894115328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-132157338576620024889439295350181 : Int) * 8629634700725528033868382208 + (1938194280583363105712578125 : Int) * 138074155211608448541894115328000) * (138074155211608448541894115328000 : Int) = (-101146230087286215198038045350181 : Int) * 138074155211608448541894115328000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P07AtanValue.hi)) = N3.frac (-101146230087286215198038045350181) (138074155211608448541894115328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380741552116084485418941153280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-805447304143 : Int) * 1380741552116084485418941153280000 ≤ (-1011462300875837531304585126164051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71391257495794937941300214759424 rfl
  have hInt80 : (-1011462300875837531304585126164051 : Int) * 1099511627776 < ((-805447304143 : Int)+1) * 1380741552116084485418941153280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1309350294620289547477640938520575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P07AtanValue.lo))) = N3.frac (-805447304143) 1099511627776 := root129_rdn_cert (-805447304143 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138074155211608448541894115328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-805447304140 : Int)-1) * 138074155211608448541894115328000 < (-101146230087286215198038045350181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58137231727096044254926727020543 rfl
  have hInt84 : (-101146230087286215198038045350181 : Int) * 1099511627776 ≤ (-805447304140 : Int) * 138074155211608448541894115328000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79936923484512404286967388307456 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P07AtanValue.hi))) = N3.frac (-805447304140) 1099511627776 := root129_rup_cert (-805447304140 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P07.g.lo = N3.frac (-805447304143) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-805447304143 : Int) * 1099511627776 = (-805447304143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P07AtanValue.lo))) = q11EdgeS002G008082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P07.g.hi = N3.frac (-201361826035) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-805447304140 : Int) * 274877906944 = (-201361826035 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P07AtanValue.hi))) = q11EdgeS002G008082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P07.l.lo = N3.frac (541236665319) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541236665319 : Int) * 2199023255552 = (541236665319 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.lo) = q11EdgeS002G008082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P07.l.hi = N3.frac (270618332661) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (270618332661 : Int) * 1099511627776 = (270618332661 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P07LogValue.hi) = q11EdgeS002G008082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P07.a.lo = N3.frac (796784504795) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (796784504795 : Int) * 549755813888 = (796784504795 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G008082P07AtanValue.lo = q11EdgeS002G008082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P07.a.hi = N3.frac (1593569009593) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1593569009593 : Int) * 1099511627776 = (1593569009593 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082P07AtanValue.hi = q11EdgeS002G008082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P07_exact : edge (q11EdgeS002G008082X - pinnedEdge 7) q11EdgeS002G008082Y = q11EdgeS002G008082P07 := by
  rw [q11EdgeS002G008082P07U_exact]
  exact q11EdgeS002G008082P07AtU_exact

end Li2Lean.P0.Q11Data
end
