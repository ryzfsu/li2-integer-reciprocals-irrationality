/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082P07U : Rat := ((48714108285923700923 : Rat) / 40113769772644525625)
def q11EdgeS003G026082P07LogArgument : Rat := ((2588414495105401613472122523755151051929 : Rat) / 1609114525372729637051224228281281640625)
def q11EdgeS003G026082P07AtanArgument : Rat := ((48714108285923700923 : Rat) / 14674813423437500000)
theorem q11EdgeS003G026082P07U_exact : q11EdgeS003G026082X - pinnedEdge 7 = q11EdgeS003G026082P07U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40113769772644525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (36 : Int) * 320910158181156205000) * (40113769772644525625 : Int) = (48714108285923700923 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 7) = N3.frac (48714108285923700923) (40113769772644525625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P07U = N3.frac (48714108285923700923) (40113769772644525625) := rfl
  have hInt9 : (40113769772644525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (40113769772644525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48714108285923700923 : Int) * 40113769772644525625 = (48714108285923700923 : Int) * 40113769772644525625 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 7) = q11EdgeS003G026082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P07LogArgument_exact : q11EdgeS003G026082P07U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P07LogArgument := by
  have hBridge1 : q11EdgeS003G026082P07U = N3.frac (48714108285923700923) (40113769772644525625) := rfl
  have hInt2 : (40113769772644525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (40113769772644525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48714108285923700923 : Int) * (48714108285923700923 : Int) * (1609114525372729637051224228281281640625 : Int) = (2373064346092700174797806117505151051929 : Int) * 40113769772644525625 * 40113769772644525625 := rfl
  have hBridge6 : (q11EdgeS003G026082P07U * q11EdgeS003G026082P07U) = N3.frac (2373064346092700174797806117505151051929) (1609114525372729637051224228281281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07U ^ 2) = (q11EdgeS003G026082P07U * q11EdgeS003G026082P07U) := pow_two q11EdgeS003G026082P07U
  have hBridge8 : (q11EdgeS003G026082P07U ^ 2) = N3.frac (2373064346092700174797806117505151051929) (1609114525372729637051224228281281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2373064346092700174797806117505151051929 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 1609114525372729637051224228281281640625) * (1609114525372729637051224228281281640625 : Int) = (2588414495105401613472122523755151051929 : Int) * 1609114525372729637051224228281281640625 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P07U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (2588414495105401613472122523755151051929) (1609114525372729637051224228281281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P07LogArgument = N3.frac (2588414495105401613472122523755151051929) (1609114525372729637051224228281281640625) := rfl
  have hInt23 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2588414495105401613472122523755151051929 : Int) * 1609114525372729637051224228281281640625 = (2588414495105401613472122523755151051929 : Int) * 1609114525372729637051224228281281640625 := rfl
  have hBridge26 : ((q11EdgeS003G026082P07U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P07AtanArgument_exact : q11EdgeS003G026082P07U / q11EdgeS003G026082Y = q11EdgeS003G026082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P07U = N3.frac (48714108285923700923) (40113769772644525625) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (40113769772644525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14674813423437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48714108285923700923 : Int) * 64182031636231241 * (14674813423437500000 : Int) = (48714108285923700923 : Int) * 40113769772644525625 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P07U / q11EdgeS003G026082Y) = N3.frac (48714108285923700923) (14674813423437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P07AtanArgument = N3.frac (48714108285923700923) (14674813423437500000) := rfl
  have hInt10 : (14674813423437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14674813423437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48714108285923700923 : Int) * 14674813423437500000 = (48714108285923700923 : Int) * 14674813423437500000 := rfl
  have hBridge13 : (q11EdgeS003G026082P07U / q11EdgeS003G026082Y) = q11EdgeS003G026082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P07LogK : Int := 1
def q11EdgeS003G026082P07LogDown : Rat := ((884334766107 : Rat) / 1099511627776)
def q11EdgeS003G026082P07LogUp : Rat := ((221083691527 : Rat) / 274877906944)
def q11EdgeS003G026082P07LogY : Rat := ((-215176861669 : Rat) / 1983846393883)
theorem q11EdgeS003G026082P07LogK_exact : logRed q11EdgeS003G026082P07LogArgument = q11EdgeS003G026082P07LogK := by
  have hBridge1 : q11EdgeS003G026082P07LogArgument = N3.frac (2588414495105401613472122523755151051929) (1609114525372729637051224228281281640625) := rfl
  have hInt2 : (1609114525372729637051224228281281640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-455410513017866968378424815397622409456 : Int) * 2588414495105401613472122523755151051929 + (732571333196922705461285438183705156289 : Int) * 1609114525372729637051224228281281640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P07LogArgument.num = (2588414495105401613472122523755151051929 : Int) ∧ q11EdgeS003G026082P07LogArgument.den = (1609114525372729637051224228281281640625 : Nat) := N3.canonical hInt2 (-455410513017866968378424815397622409456) (732571333196922705461285438183705156289) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2588414495105401613472122523755151051929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2588414495105401613472122523755151051929 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2588414495105401613472122523755151051929 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1609114525372729637051224228281281640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1609114525372729637051224228281281640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1609114525372729637051224228281281640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2588414495105401613472122523755151051929 : Int) * 1 * (1609114525372729637051224228281281640625 : Int) = (2588414495105401613472122523755151051929 : Int) * 1609114525372729637051224228281281640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P07LogArgument / pow2z (0 : Int)) = N3.frac (2588414495105401613472122523755151051929) (1609114525372729637051224228281281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1609114525372729637051224228281281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1609114525372729637051224228281281640624 rfl
  have hInt41 : (4 : Int) * 1609114525372729637051224228281281640625 < (2588414495105401613472122523755151051929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1328785383825286292211470658140326593286 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G026082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2588414495105401613472122523755151051929 : Int) - (Nat.log2 1609114525372729637051224228281281640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G026082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G026082P07LogDown_exact : rdn (q11EdgeS003G026082P07LogArgument / pow2z q11EdgeS003G026082P07LogK) = q11EdgeS003G026082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogArgument = N3.frac (2588414495105401613472122523755151051929) (1609114525372729637051224228281281640625) := rfl
  have hInt10 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3218229050745459274102448456562563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2588414495105401613472122523755151051929 : Int) * 1 * (3218229050745459274102448456562563281250 : Int) = (2588414495105401613472122523755151051929 : Int) * 1609114525372729637051224228281281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P07LogArgument / pow2z q11EdgeS003G026082P07LogK) = N3.frac (2588414495105401613472122523755151051929) (3218229050745459274102448456562563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3218229050745459274102448456562563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (884334766107 : Int) * 3218229050745459274102448456562563281250 ≤ (2588414495105401613472122523755151051929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2594951563267449101461812634608286186154 rfl
  have hInt18 : (2588414495105401613472122523755151051929 : Int) * 1099511627776 < ((884334766107 : Int)+1) * 3218229050745459274102448456562563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623277487478010172640635821954277095095 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P07LogArgument / pow2z q11EdgeS003G026082P07LogK)) = N3.frac (884334766107) 1099511627776 := root129_rdn_cert (884334766107 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P07LogDown = N3.frac (884334766107) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (884334766107 : Int) * 1099511627776 = (884334766107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P07LogArgument / pow2z q11EdgeS003G026082P07LogK)) = q11EdgeS003G026082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P07LogUp_exact : rup (q11EdgeS003G026082P07LogArgument / pow2z q11EdgeS003G026082P07LogK) = q11EdgeS003G026082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogArgument = N3.frac (2588414495105401613472122523755151051929) (1609114525372729637051224228281281640625) := rfl
  have hInt10 : (1609114525372729637051224228281281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3218229050745459274102448456562563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2588414495105401613472122523755151051929 : Int) * 1 * (3218229050745459274102448456562563281250 : Int) = (2588414495105401613472122523755151051929 : Int) * 1609114525372729637051224228281281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P07LogArgument / pow2z q11EdgeS003G026082P07LogK) = N3.frac (2588414495105401613472122523755151051929) (3218229050745459274102448456562563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3218229050745459274102448456562563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((884334766108 : Int)-1) * 3218229050745459274102448456562563281250 < (2588414495105401613472122523755151051929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2594951563267449101461812634608286186153 rfl
  have hInt18 : (2588414495105401613472122523755151051929 : Int) * 1099511627776 ≤ (884334766108 : Int) * 3218229050745459274102448456562563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623277487478010172640635821954277095096 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P07LogArgument / pow2z q11EdgeS003G026082P07LogK)) = N3.frac (884334766108) 1099511627776 := root129_rup_cert (884334766108 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P07LogUp = N3.frac (221083691527) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (884334766108 : Int) * 274877906944 = (221083691527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P07LogArgument / pow2z q11EdgeS003G026082P07LogK)) = q11EdgeS003G026082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P07LogY_exact : logCoordinate q11EdgeS003G026082P07LogDown = q11EdgeS003G026082P07LogY := by
  have hBridge1 : q11EdgeS003G026082P07LogDown = N3.frac (884334766107) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((884334766107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-215176861669 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P07LogDown - (1 : Rat)) = N3.frac (-215176861669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((884334766107 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1983846393883 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P07LogDown + (1 : Rat)) = N3.frac (1983846393883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-215176861669 : Int) * 1099511627776 * (1983846393883 : Int) = (-215176861669 : Int) * 1099511627776 * (1983846393883 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P07LogDown - (1 : Rat)) / (q11EdgeS003G026082P07LogDown + (1 : Rat))) = N3.frac (-215176861669) (1983846393883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P07LogDown = ((q11EdgeS003G026082P07LogDown - (1 : Rat)) / (q11EdgeS003G026082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P07LogDown = N3.frac (-215176861669) (1983846393883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt23 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-215176861669 : Int) * 1983846393883 = (-215176861669 : Int) * 1983846393883 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P07LogDown = q11EdgeS003G026082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P07LogH0 : Rat := ((42658420901368969529736367506484573650099133319974104878940512193579940574219365595672999104868740246988672833268963770655036 : Rat) / 42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205)
def q11EdgeS003G026082P07LogH1 : Rat := ((3624400741069708820300288271623944591215379300322971590315221040147380732431600255643978054589165071 : Rat) / 10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845)
def q11EdgeS003G026082P07LogH2 : Rat := ((553297147051959003854239800203040938689018476491297828126248988975599817696 : Rat) / 2743220818734147085774178817807319207572677815403522518066031845176371419605)
def q11EdgeS003G026082P07LogH3 : Rat := ((140691672294840502268190016607792491472017421358685 : Rat) / 975826749698246724775694751745841521773842469945423)
def q11EdgeS003G026082P07LogH4 : Rat := ((3973529217811626784653148 : Rat) / 35420818630703248618359201)
def q11EdgeS003G026082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P07LogP1 : Rat := ((46301081797719961465561 : Rat) / 3935646514522583179817689)
def q11EdgeS003G026082P07LogP2 : Rat := ((2143790175639154738624774063498126742989044721 : Rat) / 15489313487273757536122138916600659075775277300721)
def q11EdgeS003G026082P07LogP3 : Rat := ((99259804279416946625714258650186388511827568506172563856098530353481 : Rat) / 60960462638536601906092862617940426834948395897856055957022929892808253769)
def q11EdgeS003G026082P07LogP4 : Rat := ((4595836317166957923345486077750723735168352165262706088502650917736616660106267424137967841 : Rat) / 239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841)
def q11EdgeS003G026082P07LogP5 : Rat := ((212792193250079379164862598626676798690650571824330851459299066943515372408380470896972298516180253990870647023801 : Rat) / 944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449)
def q11EdgeS003G026082P07LogP6 : Rat := ((9852508745588158790767547408882861807200371759079562819766850848092267988385794247622562659266239152304865440430241156996029090808817361 : Rat) / 3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361)
theorem q11EdgeS003G026082P07LogH6_exact : hsum (q11EdgeS003G026082P07LogY ^ 2) 6 0 = q11EdgeS003G026082P07LogH6 := by
  have hBridge1 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt2 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge6 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge8 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P07LogH5_exact : hsum (q11EdgeS003G026082P07LogY ^ 2) 5 1 = q11EdgeS003G026082P07LogH5 := by
  have hBridge1 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt2 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge6 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge8 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46301081797719961465561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3935646514522583179817689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH6)) = q11EdgeS003G026082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 5 0 q11EdgeS003G026082P07LogH6 q11EdgeS003G026082P07LogH5 q11EdgeS003G026082P07LogH6_exact hBridge32
theorem q11EdgeS003G026082P07LogH4_exact : hsum (q11EdgeS003G026082P07LogY ^ 2) 4 2 = q11EdgeS003G026082P07LogH4 := by
  have hBridge1 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt2 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge6 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge8 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogH4 = N3.frac (3973529217811626784653148) (35420818630703248618359201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46301081797719961465561 : Int) * (1 : Int) * (3935646514522583179817689 : Int) = (4209189254338178315051 : Int) * 3935646514522583179817689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH5) = N3.frac (4209189254338178315051) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35420818630703248618359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3935646514522583179817689 + (4209189254338178315051 : Int) * 9) * (35420818630703248618359201 : Int) = (3973529217811626784653148 : Int) * 9 * 3935646514522583179817689 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH5)) = N3.frac (3973529217811626784653148) (35420818630703248618359201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35420818630703248618359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35420818630703248618359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3973529217811626784653148 : Int) * 35420818630703248618359201 = (3973529217811626784653148 : Int) * 35420818630703248618359201 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH5)) = q11EdgeS003G026082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 4 1 q11EdgeS003G026082P07LogH5 q11EdgeS003G026082P07LogH4 q11EdgeS003G026082P07LogH5_exact hBridge32
theorem q11EdgeS003G026082P07LogH3_exact : hsum (q11EdgeS003G026082P07LogY ^ 2) 3 3 = q11EdgeS003G026082P07LogH3 := by
  have hBridge1 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt2 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge6 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge8 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogH3 = N3.frac (140691672294840502268190016607792491472017421358685) (975826749698246724775694751745841521773842469945423) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P07LogH4 = N3.frac (3973529217811626784653148) (35420818630703248618359201) := rfl
  have hInt19 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35420818630703248618359201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139403821385463817825099250249405931681977495706489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46301081797719961465561 : Int) * (3973529217811626784653148 : Int) * (139403821385463817825099250249405931681977495706489 : Int) = (183978701339526349012966622626651398577132236028 : Int) * 3935646514522583179817689 * 35420818630703248618359201 := rfl
  have hBridge23 : ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH4) = N3.frac (183978701339526349012966622626651398577132236028) (139403821385463817825099250249405931681977495706489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139403821385463817825099250249405931681977495706489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (975826749698246724775694751745841521773842469945423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139403821385463817825099250249405931681977495706489 + (183978701339526349012966622626651398577132236028 : Int) * 7) * (975826749698246724775694751745841521773842469945423 : Int) = (140691672294840502268190016607792491472017421358685 : Int) * 7 * 139403821385463817825099250249405931681977495706489 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH4)) = N3.frac (140691672294840502268190016607792491472017421358685) (975826749698246724775694751745841521773842469945423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (975826749698246724775694751745841521773842469945423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (975826749698246724775694751745841521773842469945423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140691672294840502268190016607792491472017421358685 : Int) * 975826749698246724775694751745841521773842469945423 = (140691672294840502268190016607792491472017421358685 : Int) * 975826749698246724775694751745841521773842469945423 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH4)) = q11EdgeS003G026082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 3 2 q11EdgeS003G026082P07LogH4 q11EdgeS003G026082P07LogH3 q11EdgeS003G026082P07LogH4_exact hBridge32
theorem q11EdgeS003G026082P07LogH2_exact : hsum (q11EdgeS003G026082P07LogY ^ 2) 2 4 = q11EdgeS003G026082P07LogH2 := by
  have hBridge1 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt2 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge6 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge8 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogH2 = N3.frac (553297147051959003854239800203040938689018476491297828126248988975599817696) (2743220818734147085774178817807319207572677815403522518066031845176371419605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P07LogH3 = N3.frac (140691672294840502268190016607792491472017421358685) (975826749698246724775694751745841521773842469945423) := rfl
  have hInt19 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (975826749698246724775694751745841521773842469945423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (548644163746829417154835763561463841514535563080704503613206369035274283921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46301081797719961465561 : Int) * (140691672294840502268190016607792491472017421358685 : Int) * (548644163746829417154835763561463841514535563080704503613206369035274283921 : Int) = (930596661025917339880807328315419434896582682118664902608523988065106755 : Int) * 3935646514522583179817689 * 975826749698246724775694751745841521773842469945423 := rfl
  have hBridge23 : ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH3) = N3.frac (930596661025917339880807328315419434896582682118664902608523988065106755) (548644163746829417154835763561463841514535563080704503613206369035274283921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548644163746829417154835763561463841514535563080704503613206369035274283921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2743220818734147085774178817807319207572677815403522518066031845176371419605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 548644163746829417154835763561463841514535563080704503613206369035274283921 + (930596661025917339880807328315419434896582682118664902608523988065106755 : Int) * 5) * (2743220818734147085774178817807319207572677815403522518066031845176371419605 : Int) = (553297147051959003854239800203040938689018476491297828126248988975599817696 : Int) * 5 * 548644163746829417154835763561463841514535563080704503613206369035274283921 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH3)) = N3.frac (553297147051959003854239800203040938689018476491297828126248988975599817696) (2743220818734147085774178817807319207572677815403522518066031845176371419605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2743220818734147085774178817807319207572677815403522518066031845176371419605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2743220818734147085774178817807319207572677815403522518066031845176371419605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (553297147051959003854239800203040938689018476491297828126248988975599817696 : Int) * 2743220818734147085774178817807319207572677815403522518066031845176371419605 = (553297147051959003854239800203040938689018476491297828126248988975599817696 : Int) * 2743220818734147085774178817807319207572677815403522518066031845176371419605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH3)) = q11EdgeS003G026082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 2 3 q11EdgeS003G026082P07LogH3 q11EdgeS003G026082P07LogH2 q11EdgeS003G026082P07LogH3_exact hBridge32
theorem q11EdgeS003G026082P07LogH1_exact : hsum (q11EdgeS003G026082P07LogY ^ 2) 1 5 = q11EdgeS003G026082P07LogH1 := by
  have hBridge1 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt2 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge6 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge8 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogH1 = N3.frac (3624400741069708820300288271623944591215379300322971590315221040147380732431600255643978054589165071) (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P07LogH2 = N3.frac (553297147051959003854239800203040938689018476491297828126248988975599817696) (2743220818734147085774178817807319207572677815403522518066031845176371419605) := rfl
  have hInt19 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2743220818734147085774178817807319207572677815403522518066031845176371419605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46301081797719961465561 : Int) * (553297147051959003854239800203040938689018476491297828126248988975599817696 : Int) * (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 : Int) = (25618256464097843871428043789484923844557623605255329187113183890748508904917251456529456582367456 : Int) * 3935646514522583179817689 * 2743220818734147085774178817807319207572677815403522518066031845176371419605 := rfl
  have hBridge23 : ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH2) = N3.frac (25618256464097843871428043789484923844557623605255329187113183890748508904917251456529456582367456) (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 + (25618256464097843871428043789484923844557623605255329187113183890748508904917251456529456582367456 : Int) * 3) * (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 : Int) = (3624400741069708820300288271623944591215379300322971590315221040147380732431600255643978054589165071 : Int) * 3 * 10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH2)) = N3.frac (3624400741069708820300288271623944591215379300322971590315221040147380732431600255643978054589165071) (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3624400741069708820300288271623944591215379300322971590315221040147380732431600255643978054589165071 : Int) * 10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 = (3624400741069708820300288271623944591215379300322971590315221040147380732431600255643978054589165071 : Int) * 10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH2)) = q11EdgeS003G026082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 1 4 q11EdgeS003G026082P07LogH2 q11EdgeS003G026082P07LogH1 q11EdgeS003G026082P07LogH2_exact hBridge32
theorem q11EdgeS003G026082P07LogH0_exact : hsum (q11EdgeS003G026082P07LogY ^ 2) 0 6 = q11EdgeS003G026082P07LogH0 := by
  have hBridge1 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt2 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge6 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge8 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P07LogH0 = N3.frac (42658420901368969529736367506484573650099133319974104878940512193579940574219365595672999104868740246988672833268963770655036) (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P07LogH1 = N3.frac (3624400741069708820300288271623944591215379300322971590315221040147380732431600255643978054589165071) (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845) := rfl
  have hInt19 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46301081797719961465561 : Int) * (3624400741069708820300288271623944591215379300322971590315221040147380732431600255643978054589165071 : Int) * (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 : Int) = (167813675179985434237016943412266936473808159425985819648555251780797209641647465195734847339247803884332449533268510619831 : Int) * 3935646514522583179817689 * 10796347453816832929286580683503379002112465030153148783384323568769896670580049012562345794020392845 := rfl
  have hBridge23 : ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH1) = N3.frac (167813675179985434237016943412266936473808159425985819648555251780797209641647465195734847339247803884332449533268510619831) (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 + (167813675179985434237016943412266936473808159425985819648555251780797209641647465195734847339247803884332449533268510619831 : Int) * 1) * (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 : Int) = (42658420901368969529736367506484573650099133319974104878940512193579940574219365595672999104868740246988672833268963770655036 : Int) * 1 * 42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH1)) = N3.frac (42658420901368969529736367506484573650099133319974104878940512193579940574219365595672999104868740246988672833268963770655036) (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42658420901368969529736367506484573650099133319974104878940512193579940574219365595672999104868740246988672833268963770655036 : Int) * 42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 = (42658420901368969529736367506484573650099133319974104878940512193579940574219365595672999104868740246988672833268963770655036 : Int) * 42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P07LogY ^ 2) * q11EdgeS003G026082P07LogH1)) = q11EdgeS003G026082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 0 5 q11EdgeS003G026082P07LogH1 q11EdgeS003G026082P07LogH0 q11EdgeS003G026082P07LogH1_exact hBridge32
theorem q11EdgeS003G026082P07LogP0_exact : (q11EdgeS003G026082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P07LogP0 := by
  have hBridge1 : q11EdgeS003G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P07LogP1_exact : (q11EdgeS003G026082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P07LogP1 := by
  have hBridge1 : q11EdgeS003G026082P07LogP1 = N3.frac (46301081797719961465561) (3935646514522583179817689) := rfl
  have hBridge2 : q11EdgeS003G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt4 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge8 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge10 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46301081797719961465561 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1 * 3935646514522583179817689 := rfl
  have hBridge15 : (q11EdgeS003G026082P07LogP0 * (q11EdgeS003G026082P07LogY ^ 2)) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46301081797719961465561 : Int) * 3935646514522583179817689 = (46301081797719961465561 : Int) * 3935646514522583179817689 := rfl
  have hBridge19 : (q11EdgeS003G026082P07LogP0 * (q11EdgeS003G026082P07LogY ^ 2)) = q11EdgeS003G026082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 0 q11EdgeS003G026082P07LogP0 q11EdgeS003G026082P07LogP1 q11EdgeS003G026082P07LogP0_exact hBridge19
theorem q11EdgeS003G026082P07LogP2_exact : (q11EdgeS003G026082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P07LogP2 := by
  have hBridge1 : q11EdgeS003G026082P07LogP2 = N3.frac (2143790175639154738624774063498126742989044721) (15489313487273757536122138916600659075775277300721) := rfl
  have hBridge2 : q11EdgeS003G026082P07LogP1 = N3.frac (46301081797719961465561) (3935646514522583179817689) := rfl
  have hBridge3 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt4 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge8 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge10 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge9.trans hBridge8
  have hInt11 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15489313487273757536122138916600659075775277300721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46301081797719961465561 : Int) * (46301081797719961465561 : Int) * (15489313487273757536122138916600659075775277300721 : Int) = (2143790175639154738624774063498126742989044721 : Int) * 3935646514522583179817689 * 3935646514522583179817689 := rfl
  have hBridge15 : (q11EdgeS003G026082P07LogP1 * (q11EdgeS003G026082P07LogY ^ 2)) = N3.frac (2143790175639154738624774063498126742989044721) (15489313487273757536122138916600659075775277300721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15489313487273757536122138916600659075775277300721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15489313487273757536122138916600659075775277300721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2143790175639154738624774063498126742989044721 : Int) * 15489313487273757536122138916600659075775277300721 = (2143790175639154738624774063498126742989044721 : Int) * 15489313487273757536122138916600659075775277300721 := rfl
  have hBridge19 : (q11EdgeS003G026082P07LogP1 * (q11EdgeS003G026082P07LogY ^ 2)) = q11EdgeS003G026082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 1 q11EdgeS003G026082P07LogP1 q11EdgeS003G026082P07LogP2 q11EdgeS003G026082P07LogP1_exact hBridge19
theorem q11EdgeS003G026082P07LogP3_exact : (q11EdgeS003G026082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P07LogP3 := by
  have hBridge1 : q11EdgeS003G026082P07LogP3 = N3.frac (99259804279416946625714258650186388511827568506172563856098530353481) (60960462638536601906092862617940426834948395897856055957022929892808253769) := rfl
  have hBridge2 : q11EdgeS003G026082P07LogP2 = N3.frac (2143790175639154738624774063498126742989044721) (15489313487273757536122138916600659075775277300721) := rfl
  have hBridge3 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt4 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge8 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge10 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge9.trans hBridge8
  have hInt11 : (15489313487273757536122138916600659075775277300721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60960462638536601906092862617940426834948395897856055957022929892808253769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2143790175639154738624774063498126742989044721 : Int) * (46301081797719961465561 : Int) * (60960462638536601906092862617940426834948395897856055957022929892808253769 : Int) = (99259804279416946625714258650186388511827568506172563856098530353481 : Int) * 15489313487273757536122138916600659075775277300721 * 3935646514522583179817689 := rfl
  have hBridge15 : (q11EdgeS003G026082P07LogP2 * (q11EdgeS003G026082P07LogY ^ 2)) = N3.frac (99259804279416946625714258650186388511827568506172563856098530353481) (60960462638536601906092862617940426834948395897856055957022929892808253769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60960462638536601906092862617940426834948395897856055957022929892808253769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60960462638536601906092862617940426834948395897856055957022929892808253769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99259804279416946625714258650186388511827568506172563856098530353481 : Int) * 60960462638536601906092862617940426834948395897856055957022929892808253769 = (99259804279416946625714258650186388511827568506172563856098530353481 : Int) * 60960462638536601906092862617940426834948395897856055957022929892808253769 := rfl
  have hBridge19 : (q11EdgeS003G026082P07LogP2 * (q11EdgeS003G026082P07LogY ^ 2)) = q11EdgeS003G026082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 2 q11EdgeS003G026082P07LogP2 q11EdgeS003G026082P07LogP3 q11EdgeS003G026082P07LogP2_exact hBridge19
theorem q11EdgeS003G026082P07LogP4_exact : (q11EdgeS003G026082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P07LogP4 := by
  have hBridge1 : q11EdgeS003G026082P07LogP4 = N3.frac (4595836317166957923345486077750723735168352165262706088502650917736616660106267424137967841) (239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841) := rfl
  have hBridge2 : q11EdgeS003G026082P07LogP3 = N3.frac (99259804279416946625714258650186388511827568506172563856098530353481) (60960462638536601906092862617940426834948395897856055957022929892808253769) := rfl
  have hBridge3 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt4 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge8 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge10 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge9.trans hBridge8
  have hInt11 : (60960462638536601906092862617940426834948395897856055957022929892808253769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99259804279416946625714258650186388511827568506172563856098530353481 : Int) * (46301081797719961465561 : Int) * (239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841 : Int) = (4595836317166957923345486077750723735168352165262706088502650917736616660106267424137967841 : Int) * 60960462638536601906092862617940426834948395897856055957022929892808253769 * 3935646514522583179817689 := rfl
  have hBridge15 : (q11EdgeS003G026082P07LogP3 * (q11EdgeS003G026082P07LogY ^ 2)) = N3.frac (4595836317166957923345486077750723735168352165262706088502650917736616660106267424137967841) (239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4595836317166957923345486077750723735168352165262706088502650917736616660106267424137967841 : Int) * 239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841 = (4595836317166957923345486077750723735168352165262706088502650917736616660106267424137967841 : Int) * 239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841 := rfl
  have hBridge19 : (q11EdgeS003G026082P07LogP3 * (q11EdgeS003G026082P07LogY ^ 2)) = q11EdgeS003G026082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 3 q11EdgeS003G026082P07LogP3 q11EdgeS003G026082P07LogP4 q11EdgeS003G026082P07LogP3_exact hBridge19
theorem q11EdgeS003G026082P07LogP5_exact : (q11EdgeS003G026082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P07LogP5 := by
  have hBridge1 : q11EdgeS003G026082P07LogP5 = N3.frac (212792193250079379164862598626676798690650571824330851459299066943515372408380470896972298516180253990870647023801) (944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449) := rfl
  have hBridge2 : q11EdgeS003G026082P07LogP4 = N3.frac (4595836317166957923345486077750723735168352165262706088502650917736616660106267424137967841) (239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841) := rfl
  have hBridge3 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt4 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge8 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge10 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge9.trans hBridge8
  have hInt11 : (239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4595836317166957923345486077750723735168352165262706088502650917736616660106267424137967841 : Int) * (46301081797719961465561 : Int) * (944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449 : Int) = (212792193250079379164862598626676798690650571824330851459299066943515372408380470896972298516180253990870647023801 : Int) * 239918832307040731761924015188963977824721445114514417408540523750442148235112200279163239867119841 * 3935646514522583179817689 := rfl
  have hBridge15 : (q11EdgeS003G026082P07LogP4 * (q11EdgeS003G026082P07LogY ^ 2)) = N3.frac (212792193250079379164862598626676798690650571824330851459299066943515372408380470896972298516180253990870647023801) (944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212792193250079379164862598626676798690650571824330851459299066943515372408380470896972298516180253990870647023801 : Int) * 944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449 = (212792193250079379164862598626676798690650571824330851459299066943515372408380470896972298516180253990870647023801 : Int) * 944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449 := rfl
  have hBridge19 : (q11EdgeS003G026082P07LogP4 * (q11EdgeS003G026082P07LogY ^ 2)) = q11EdgeS003G026082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 4 q11EdgeS003G026082P07LogP4 q11EdgeS003G026082P07LogP5 q11EdgeS003G026082P07LogP4_exact hBridge19
theorem q11EdgeS003G026082P07LogP6_exact : (q11EdgeS003G026082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P07LogP6 := by
  have hBridge1 : q11EdgeS003G026082P07LogP6 = N3.frac (9852508745588158790767547408882861807200371759079562819766850848092267988385794247622562659266239152304865440430241156996029090808817361) (3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361) := rfl
  have hBridge2 : q11EdgeS003G026082P07LogP5 = N3.frac (212792193250079379164862598626676798690650571824330851459299066943515372408380470896972298516180253990870647023801) (944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449) := rfl
  have hBridge3 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hInt4 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge8 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge10 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge9.trans hBridge8
  have hInt11 : (944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212792193250079379164862598626676798690650571824330851459299066943515372408380470896972298516180253990870647023801 : Int) * (46301081797719961465561 : Int) * (3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361 : Int) = (9852508745588158790767547408882861807200371759079562819766850848092267988385794247622562659266239152304865440430241156996029090808817361 : Int) * 944235716137532979899985568068273482525007225789958201317599043151092074768393736232828094611766498735652008527459894667449 * 3935646514522583179817689 := rfl
  have hBridge15 : (q11EdgeS003G026082P07LogP5 * (q11EdgeS003G026082P07LogY ^ 2)) = N3.frac (9852508745588158790767547408882861807200371759079562819766850848092267988385794247622562659266239152304865440430241156996029090808817361) (3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9852508745588158790767547408882861807200371759079562819766850848092267988385794247622562659266239152304865440430241156996029090808817361 : Int) * 3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361 = (9852508745588158790767547408882861807200371759079562819766850848092267988385794247622562659266239152304865440430241156996029090808817361 : Int) * 3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361 := rfl
  have hBridge19 : (q11EdgeS003G026082P07LogP5 * (q11EdgeS003G026082P07LogY ^ 2)) = q11EdgeS003G026082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07LogY ^ 2) 5 q11EdgeS003G026082P07LogP5 q11EdgeS003G026082P07LogP6 q11EdgeS003G026082P07LogP5_exact hBridge19
def q11EdgeS003G026082P07LogPositive : QI := ⟨((522665475481 : Rat) / 1099511627776), ((522665475485 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G026082P07LogPositive_exact : logPos q11EdgeS003G026082P07LogArgument q11EdgeS003G026082P07LogK = q11EdgeS003G026082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P07LogArgument q11EdgeS003G026082P07LogK q11EdgeS003G026082P07LogDown q11EdgeS003G026082P07LogUp q11EdgeS003G026082P07LogY q11EdgeS003G026082P07LogH0 q11EdgeS003G026082P07LogP6 q11EdgeS003G026082P07LogPositive
    q11EdgeS003G026082P07LogDown_exact q11EdgeS003G026082P07LogUp_exact q11EdgeS003G026082P07LogY_exact q11EdgeS003G026082P07LogH0_exact q11EdgeS003G026082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P07LogDown = N3.frac (884334766107) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P07LogUp = N3.frac (221083691527) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082P07LogY = N3.frac (-215176861669) (1983846393883) := rfl
  have hBridge7 : q11EdgeS003G026082P07LogH0 = N3.frac (42658420901368969529736367506484573650099133319974104878940512193579940574219365595672999104868740246988672833268963770655036) (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205) := rfl
  have hBridge8 : q11EdgeS003G026082P07LogP6 = N3.frac (9852508745588158790767547408882861807200371759079562819766850848092267988385794247622562659266239152304865440430241156996029090808817361) (3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (884334766107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884334766106 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1983846393883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1983846393882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-215176861669 : Int) * 1 < (0 : Int) * 1983846393883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215176861668 rfl
  have hBridge16 : q11EdgeS003G026082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082P07LogY) = N3.frac (215176861669) (1983846393883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-215176861669) (1983846393883))
  have hInt18 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-215176861669 : Int) * (42658420901368969529736367506484573650099133319974104878940512193579940574219365595672999104868740246988672833268963770655036 : Int) * (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 : Int) = (-9179105133311849049229158332981377564789823618528856680197880583557958622832040858441066713346701744528574548054214118349211322890215084 : Int) * 1983846393883 * 42490607226188984095499350563072306713625325160548119059291956941799143364577718130477264257529492443104340383735695260035205 := rfl
  have hBridge22 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0) = N3.frac (-9179105133311849049229158332981377564789823618528856680197880583557958622832040858441066713346701744528574548054214118349211322890215084) (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9179105133311849049229158332981377564789823618528856680197880583557958622832040858441066713346701744528574548054214118349211322890215084 : Int) * (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 : Int) = (-18358210266623698098458316665962755129579647237057713360395761167115917245664081716882133426693403489057149096108428236698422645780430168 : Int) * 1 * 84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) = N3.frac (-18358210266623698098458316665962755129579647237057713360395761167115917245664081716882133426693403489057149096108428236698422645780430168) (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7372326334453718273498329025198416041693604236714346916656666111616559146672217246247393304824472171608812196486962845237671820513129419718150852148085301706763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215176861669 : Int) * (9852508745588158790767547408882861807200371759079562819766850848092267988385794247622562659266239152304865440430241156996029090808817361 : Int) * (7372326334453718273498329025198416041693604236714346916656666111616559146672217246247393304824472171608812196486962845237671820513129419718150852148085301706763 : Int) = (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509 : Int) * 1983846393883 * 3716178005104416919939995013964471010514863150712557589924996657597969127649698283133511597849592899760168914448173051561424501873916800051102705361 := rfl
  have hBridge32 : ((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) = N3.frac (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509) (7372326334453718273498329025198416041693604236714346916656666111616559146672217246247393304824472171608812196486962845237671820513129419718150852148085301706763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1983846393883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-215176861669 : Int) * (-215176861669 : Int) * (3935646514522583179817689 : Int) = (46301081797719961465561 : Int) * 1983846393883 * 1983846393883 := rfl
  have hBridge37 : (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) = N3.frac (46301081797719961465561) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082P07LogY ^ 2) = (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogY) := pow_two q11EdgeS003G026082P07LogY
  have hBridge39 : (q11EdgeS003G026082P07LogY ^ 2) = N3.frac (46301081797719961465561) (3935646514522583179817689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3935646514522583179817689 - (46301081797719961465561 : Int) * 1) * (3935646514522583179817689 : Int) = (3889345432724863218352128 : Int) * 1 * 3935646514522583179817689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2)) = N3.frac (3889345432724863218352128) (3935646514522583179817689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7372326334453718273498329025198416041693604236714346916656666111616559146672217246247393304824472171608812196486962845237671820513129419718150852148085301706763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3935646514522583179817689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7285594285883946270282622213174897455238533918578536209054452090044613176098257902958656637346370725017023268093850867649446440546182402246669438292545058635776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3889345432724863218352128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509 : Int) * 3935646514522583179817689 * (7285594285883946270282622213174897455238533918578536209054452090044613176098257902958656637346370725017023268093850867649446440546182402246669438292545058635776 : Int) = (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509 : Int) * 7372326334453718273498329025198416041693604236714346916656666111616559146672217246247393304824472171608812196486962845237671820513129419718150852148085301706763 * (3889345432724863218352128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))) = N3.frac (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509) (7285594285883946270282622213174897455238533918578536209054452090044613176098257902958656637346370725017023268093850867649446440546182402246669438292545058635776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7285594285883946270282622213174897455238533918578536209054452090044613176098257902958656637346370725017023268093850867649446440546182402246669438292545058635776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509 : Int) * (3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888 : Int) = (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509 : Int) * 1 * 7285594285883946270282622213174897455238533918578536209054452090044613176098257902958656637346370725017023268093850867649446440546182402246669438292545058635776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2)))) = N3.frac (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509) (3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G026082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G026082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((221083691527 : Int) * 1099511627776 - (884334766107 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G026082P07LogUp - q11EdgeS003G026082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (884334766107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (884334766107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (884334766107 : Int) = (1 : Int) * 1099511627776 * (884334766107 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082P07LogUp - q11EdgeS003G026082P07LogDown) / q11EdgeS003G026082P07LogDown) = N3.frac (1) (884334766107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18358210266623698098458316665962755129579647237057713360395761167115917245664081716882133426693403489057149096108428236698422645780430168 : Int) * 3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888 - (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509 : Int) * 84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015) * (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) = (-11900236875614396085210942511146873817402349294711538916207150623906843681529598274888647079831354917108160620782982638235614625496119192879230944058222729232219 : Int) * 84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 * 3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) = N3.frac (-11900236875614396085210942511146873817402349294711538916207150623906843681529598274888647079831354917108160620782982638235614625496119192879230944058222729232219) (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11900236875614396085210942511146873817402349294711538916207150623906843681529598274888647079831354917108160620782982638235614625496119192879230944058222729232219 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320) * (5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 : Int) = (2477138677512778782739023092923900019713727042588932687463477939509785589380863453331781166353885731379931946461834956835831365566609837154919046908161830736015066528728485269 : Int) * 54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) + ((q11EdgeS003G026082P07LogK : Rat) * L2.lo)) = N3.frac (2477138677512778782739023092923900019713727042588932687463477939509785589380863453331781166353885731379931946461834956835831365566609837154919046908161830736015066528728485269) (5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18358210266623698098458316665962755129579647237057713360395761167115917245664081716882133426693403489057149096108428236698422645780430168 : Int) * 3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888 + (2120031911442035958165394863135586936912797742168837283633967243771705281485366947425376097456216323117375853391116761283245063255268732613382635509 : Int) * 84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015) * (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) = (-11900236875550795127867681432401911971508281686604154983942085505397824664216447116444086071408593634184474131089461362633881122657621840981572882079821250166949 : Int) * 84294837919573957414915627104719441219208132101336694015474891042254339473916033672240149175019131013771845220179427465806657406876651015 * 3642797142941973135141311106587448727619266959289268104527226045022306588049128951479328318673185362508511634046925433824723220273091201123334719146272529317888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) = N3.frac (-11900236875550795127867681432401911971508281686604154983942085505397824664216447116444086071408593634184474131089461362633881122657621840981572882079821250166949) (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (884334766107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11900236875550795127867681432401911971508281686604154983942085505397824664216447116444086071408593634184474131089461362633881122657621840981572882079821250166949 : Int) * 884334766107 + (1 : Int) * 54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320) * (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) = (-11900236875489006358231638198208783980721875087386338528365767406849562507427430243116375998291186705328603232251532504892868717713810640670684539617454495105189 : Int) * 54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 * 884334766107 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) + ((q11EdgeS003G026082P07LogUp - q11EdgeS003G026082P07LogDown) / q11EdgeS003G026082P07LogDown)) = N3.frac (-11900236875489006358231638198208783980721875087386338528365767406849562507427430243116375998291186705328603232251532504892868717713810640670684539617454495105189) (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11900236875489006358231638198208783980721875087386338528365767406849562507427430243116375998291186705328603232251532504892868717713810640670684539617454495105189 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320) * (5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 : Int) = (2477138677524736878960369592374795275156116900255330937924643579525065377938877028165422760321409796974771739982910006596685474595713348365924949460276756324992882231852921451 : Int) * 54641957144129597027119666598811730914289004389339021567908390675334598820736934272189924780097780437627674510703881507370848304096368016850020787194087939768320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) + ((q11EdgeS003G026082P07LogUp - q11EdgeS003G026082P07LogDown) / q11EdgeS003G026082P07LogDown)) + ((q11EdgeS003G026082P07LogK : Rat) * L2.hi)) = N3.frac (2477138677524736878960369592374795275156116900255330937924643579525065377938877028165422760321409796974771739982910006596685474595713348365924949460276756324992882231852921451) (5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (522665475481 : Int) * 5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 ≤ (2477138677512778782739023092923900019713727042588932687463477939509785589380863453331781166353885731379931946461834956835831365566609837154919046908161830736015066528728485269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2819005193319597216872204415575621467897790679794911620980494804049172724558335497056561805495034114600582720635870495280600849804250095907560368982704154663190705657027231744 rfl
  have hInt115 : (2477138677512778782739023092923900019713727042588932687463477939509785589380863453331781166353885731379931946461834956835831365566609837154919046908161830736015066528728485269 : Int) * 1099511627776 < ((522665475481 : Int)+1) * 5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2392057919333142978127458613028097376924997977330468090924831149943155806777202820832644582987801696788164924809369669225438607907576993101726586583138277336809294342972768255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) + ((q11EdgeS003G026082P07LogK : Rat) * L2.lo))) = N3.frac (522665475481) 1099511627776 := root129_rdn_cert (522665475481 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((522665475485 : Int)-1) * 5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 < (2477138677524736878960369592374795275156116900255330937924643579525065377938877028165422760321409796974771739982910006596685474595713348365924949460276756324992882231852921451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333881696796101041646547821701860327803917852053548012825638771566792604993777932400590082682225760731306308317050944410263046278933750299614008047290526358473501210077822975 rfl
  have hInt119 : (2477138677524736878960369592374795275156116900255330937924643579525065377938877028165422760321409796974771739982910006596685474595713348365924949460276756324992882231852921451 : Int) * 1099511627776 ≤ (522665475485 : Int) * 5211063112652740194999663028603718844822788657125379711905325953992328531335538317889206388482835811388747645445240164506039457711827089009286955565842432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4877181415856639153353115206901858517018870805071831699079687182425535926341760385488616305800610050657441337128189220095776411432893338709672947518551905641526498789922177024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) + ((q11EdgeS003G026082P07LogUp - q11EdgeS003G026082P07LogDown) / q11EdgeS003G026082P07LogDown)) + ((q11EdgeS003G026082P07LogK : Rat) * L2.hi))) = N3.frac (522665475485) 1099511627776 := root129_rup_cert (522665475485 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082P07LogPositive.lo = N3.frac (522665475481) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G026082P07LogPositive.hi = N3.frac (522665475485) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (522665475481 : Int) * 1099511627776 = (522665475481 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) + ((q11EdgeS003G026082P07LogK : Rat) * L2.lo))) = q11EdgeS003G026082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (522665475485 : Int) * 1099511627776 = (522665475485 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082P07LogY * q11EdgeS003G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P07LogY) * q11EdgeS003G026082P07LogP6) / ((1 : Rat) - (q11EdgeS003G026082P07LogY ^ 2))))) + ((q11EdgeS003G026082P07LogUp - q11EdgeS003G026082P07LogDown) / q11EdgeS003G026082P07LogDown)) + ((q11EdgeS003G026082P07LogK : Rat) * L2.hi))) = q11EdgeS003G026082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082P07LogValue : QI := ⟨((522665475481 : Rat) / 1099511627776), ((522665475485 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G026082P07LogValue_exact : logI q11EdgeS003G026082P07LogArgument = q11EdgeS003G026082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P07LogArgument q11EdgeS003G026082P07LogK q11EdgeS003G026082P07LogPositive q11EdgeS003G026082P07LogValue q11EdgeS003G026082P07LogK_exact q11EdgeS003G026082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P07LogArgument = N3.frac (2588414495105401613472122523755151051929) (1609114525372729637051224228281281640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1609114525372729637051224228281281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1609114525372729637051224228281281640624 rfl
  have hInt7 : (0 : Int) * 1609114525372729637051224228281281640625 < (2588414495105401613472122523755151051929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2588414495105401613472122523755151051928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P07LogPositive.lo = N3.frac (522665475481) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G026082P07LogPositive.hi = N3.frac (522665475485) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G026082P07LogValue.lo = N3.frac (522665475481) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G026082P07LogValue.hi = N3.frac (522665475485) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (522665475481 : Int) * 1099511627776 = (522665475481 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G026082P07LogPositive.lo = q11EdgeS003G026082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (522665475485 : Int) * 1099511627776 = (522665475485 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G026082P07LogPositive.hi = q11EdgeS003G026082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P07AtanMagnitude : Rat := ((48714108285923700923 : Rat) / 14674813423437500000)
def q11EdgeS003G026082P07AtanReduced : Rat := ((14674813423437500000 : Rat) / 48714108285923700923)
def q11EdgeS003G026082P07AtanRatio : Rat := ((9985145407826299077 : Rat) / 209531246567132303692)
def q11EdgeS003G026082P07AtanDown : Rat := ((26198439757 : Rat) / 549755813888)
def q11EdgeS003G026082P07AtanUp : Rat := ((52396879515 : Rat) / 1099511627776)
def q11EdgeS003G026082P07AtanIndex : Nat := 1
theorem q11EdgeS003G026082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P07AtanArgument = q11EdgeS003G026082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P07AtanArgument = N3.frac (48714108285923700923) (14674813423437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14674813423437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14674813423437499999 rfl
  have hInt5 : (0 : Int) * 14674813423437500000 ≤ (48714108285923700923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48714108285923700923 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P07AtanMagnitude = N3.frac (48714108285923700923) (14674813423437500000) := rfl
  have hInt8 : (14674813423437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14674813423437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48714108285923700923 : Int) * 14674813423437500000 = (48714108285923700923 : Int) * 14674813423437500000 := rfl
  have hBridge11 : q11EdgeS003G026082P07AtanArgument = q11EdgeS003G026082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P07AtanMagnitude = q11EdgeS003G026082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P07AtanMagnitude = N3.frac (48714108285923700923) (14674813423437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14674813423437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14674813423437499999 rfl
  have hInt5 : (1 : Int) * 14674813423437500000 < (48714108285923700923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34039294862486200922 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14674813423437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14674813423437500000 * (48714108285923700923 : Int) = (14674813423437500000 : Int) * 1 * (48714108285923700923 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P07AtanMagnitude) = N3.frac (14674813423437500000) (48714108285923700923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P07AtanReduced = N3.frac (14674813423437500000) (48714108285923700923) := rfl
  have hInt14 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14674813423437500000 : Int) * 48714108285923700923 = (14674813423437500000 : Int) * 48714108285923700923 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P07AtanMagnitude) = q11EdgeS003G026082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P07AtanIndex_exact : atIdx q11EdgeS003G026082P07AtanReduced = q11EdgeS003G026082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P07AtanReduced = N3.frac (14674813423437500000) (48714108285923700923) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (48714108285923700923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48714108285923700922 rfl
  have hInt12 : (1 : Int) * 48714108285923700923 ≤ (14674813423437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68684399101576299077 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (48714108285923700923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48714108285923700922 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (14674813423437500000 : Int) * 8 < (3 : Int) * 48714108285923700923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28743817470271102768 rfl
  have hBridge25 : q11EdgeS003G026082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P07AtanIndex]
theorem q11EdgeS003G026082P07AtanRatio_exact : (q11EdgeS003G026082P07AtanReduced - (q11EdgeS003G026082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P07AtanReduced * ((q11EdgeS003G026082P07AtanIndex : Rat) / 4)) = q11EdgeS003G026082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P07AtanReduced = N3.frac (14674813423437500000) (48714108285923700923) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194856433143694803692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14674813423437500000 : Int) * 4 - (1 : Int) * 48714108285923700923) * (194856433143694803692 : Int) = (9985145407826299077 : Int) * 48714108285923700923 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P07AtanReduced - ((q11EdgeS003G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (9985145407826299077) (194856433143694803692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14674813423437500000 : Int) * (1 : Int) * (48714108285923700923 : Int) = (3668703355859375000 : Int) * 48714108285923700923 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P07AtanReduced * ((q11EdgeS003G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3668703355859375000) (48714108285923700923) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 48714108285923700923 + (3668703355859375000 : Int) * 1) * (48714108285923700923 : Int) = (52382811641783075923 : Int) * 1 * 48714108285923700923 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P07AtanReduced * ((q11EdgeS003G026082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (52382811641783075923) (48714108285923700923) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (194856433143694803692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48714108285923700923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209531246567132303692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52382811641783075923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9985145407826299077 : Int) * 48714108285923700923 * (209531246567132303692 : Int) = (9985145407826299077 : Int) * 194856433143694803692 * (52382811641783075923 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P07AtanReduced - ((q11EdgeS003G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P07AtanReduced * ((q11EdgeS003G026082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9985145407826299077) (209531246567132303692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P07AtanRatio = N3.frac (9985145407826299077) (209531246567132303692) := rfl
  have hInt35 : (209531246567132303692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (209531246567132303692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9985145407826299077 : Int) * 209531246567132303692 = (9985145407826299077 : Int) * 209531246567132303692 := rfl
  have hBridge38 : ((q11EdgeS003G026082P07AtanReduced - ((q11EdgeS003G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P07AtanReduced * ((q11EdgeS003G026082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P07AtanDown_exact : rdn q11EdgeS003G026082P07AtanRatio = q11EdgeS003G026082P07AtanDown := by
  have hBridge1 : q11EdgeS003G026082P07AtanRatio = N3.frac (9985145407826299077) (209531246567132303692) := rfl
  have hInt2 : 0 < (209531246567132303692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52396879514 : Int) * 209531246567132303692 ≤ (9985145407826299077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142888038967094997064 rfl
  have hInt4 : (9985145407826299077 : Int) * 1099511627776 < ((52396879514 : Int)+1) * 209531246567132303692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66643207600037306627 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P07AtanRatio) = N3.frac (52396879514) 1099511627776 := root129_rdn_cert (52396879514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52396879514 : Int) * 549755813888 = (26198439757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P07AtanRatio) = q11EdgeS003G026082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P07AtanUp_exact : rup q11EdgeS003G026082P07AtanRatio = q11EdgeS003G026082P07AtanUp := by
  have hBridge1 : q11EdgeS003G026082P07AtanRatio = N3.frac (9985145407826299077) (209531246567132303692) := rfl
  have hInt2 : 0 < (209531246567132303692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52396879515 : Int)-1) * 209531246567132303692 < (9985145407826299077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142888038967094997063 rfl
  have hInt4 : (9985145407826299077 : Int) * 1099511627776 ≤ (52396879515 : Int) * 209531246567132303692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66643207600037306628 rfl
  have hBridge5 : (rup q11EdgeS003G026082P07AtanRatio) = N3.frac (52396879515) 1099511627776 := root129_rup_cert (52396879515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P07AtanUp = N3.frac (52396879515) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52396879515 : Int) * 1099511627776 = (52396879515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P07AtanRatio) = q11EdgeS003G026082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P07AtanH0 : Rat := ((1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G026082P07AtanH1 : Rat := ((1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G026082P07AtanH2 : Rat := ((2728665965243061347425780234831669151106099229950954839908314859678941691 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G026082P07AtanH3 : Rat := ((9027098252565252164760298142176723945386562794415 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G026082P07AtanH4 : Rat := ((3318368779728919806470543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G026082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P07AtanP1 : Rat := ((686358245701158219049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G026082P07AtanP2 : Rat := ((471087641441971474879217266149965466464401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G026082P07AtanP3 : Rat := ((323334887151607782527607755374160025089953044755276939918574649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G026082P07AtanP4 : Rat := ((221923565919359480175621228281023346602482640757038967855128308227217380967400288801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G026082P07AtanP5 : Rat := ((152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G026082P07AtanP6 : Rat := ((104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G026082P07AtanH6_exact : hsum (-q11EdgeS003G026082P07AtanDown ^ 2) 6 0 = q11EdgeS003G026082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge8 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (-686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P07AtanH5_exact : hsum (-q11EdgeS003G026082P07AtanDown ^ 2) 5 1 = q11EdgeS003G026082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge8 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (-686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-686358245701158219049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH6)) = q11EdgeS003G026082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P07AtanDown ^ 2) 5 0 q11EdgeS003G026082P07AtanH6 q11EdgeS003G026082P07AtanH5 q11EdgeS003G026082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f2b178929b6440a : q11EdgeS003G026082P07AtanH4 = N3.frac (3318368779728919806470543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanH4_exact : hsum (-q11EdgeS003G026082P07AtanDown ^ 2) 4 2 = q11EdgeS003G026082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge8 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (-686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P07AtanH4 = N3.frac (3318368779728919806470543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5f2b178929b6440a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-686358245701158219049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-686358245701158219049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH5) = N3.frac (-686358245701158219049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-686358245701158219049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318368779728919806470543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH5)) = N3.frac (3318368779728919806470543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318368779728919806470543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318368779728919806470543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH5)) = q11EdgeS003G026082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P07AtanDown ^ 2) 4 1 q11EdgeS003G026082P07AtanH5 q11EdgeS003G026082P07AtanH4 q11EdgeS003G026082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7af74b311af6a4ef : q11EdgeS003G026082P07AtanH3 = N3.frac (9027098252565252164760298142176723945386562794415) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanH3_exact : hsum (-q11EdgeS003G026082P07AtanDown ^ 2) 3 3 = q11EdgeS003G026082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge8 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (-686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P07AtanH3 = N3.frac (9027098252565252164760298142176723945386562794415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7af74b311af6a4ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P07AtanH4 = N3.frac (3318368779728919806470543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5f2b178929b6440a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-686358245701158219049 : Int) * (3318368779728919806470543 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2277589774244234517857394322182462676359973607 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH4) = N3.frac (-2277589774244234517857394322182462676359973607) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2277589774244234517857394322182462676359973607 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9027098252565252164760298142176723945386562794415 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH4)) = N3.frac (9027098252565252164760298142176723945386562794415) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9027098252565252164760298142176723945386562794415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9027098252565252164760298142176723945386562794415 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH4)) = q11EdgeS003G026082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P07AtanDown ^ 2) 3 2 q11EdgeS003G026082P07AtanH4 q11EdgeS003G026082P07AtanH3 q11EdgeS003G026082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db34655703122a2b : q11EdgeS003G026082P07AtanH2 = N3.frac (2728665965243061347425780234831669151106099229950954839908314859678941691) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanH2_exact : hsum (-q11EdgeS003G026082P07AtanDown ^ 2) 2 4 = q11EdgeS003G026082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge8 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (-686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P07AtanH2 = N3.frac (2728665965243061347425780234831669151106099229950954839908314859678941691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_db34655703122a2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P07AtanH3 = N3.frac (9027098252565252164760298142176723945386562794415) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7af74b311af6a4ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-686358245701158219049 : Int) * (9027098252565252164760298142176723945386562794415 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-885117617200382479676617326006585612907984605703647187208946589115905 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH3) = N3.frac (-885117617200382479676617326006585612907984605703647187208946589115905) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-885117617200382479676617326006585612907984605703647187208946589115905 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2728665965243061347425780234831669151106099229950954839908314859678941691 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH3)) = N3.frac (2728665965243061347425780234831669151106099229950954839908314859678941691) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2728665965243061347425780234831669151106099229950954839908314859678941691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2728665965243061347425780234831669151106099229950954839908314859678941691 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH3)) = q11EdgeS003G026082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P07AtanDown ^ 2) 2 3 q11EdgeS003G026082P07AtanH3 q11EdgeS003G026082P07AtanH2 q11EdgeS003G026082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce13a84f19b740cf : q11EdgeS003G026082P07AtanH1 = N3.frac (1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanH1_exact : hsum (-q11EdgeS003G026082P07AtanDown ^ 2) 1 5 = q11EdgeS003G026082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge8 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (-686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P07AtanH1 = N3.frac (1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce13a84f19b740cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P07AtanH2 = N3.frac (2728665965243061347425780234831669151106099229950954839908314859678941691) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_db34655703122a2b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-686358245701158219049 : Int) * (2728665965243061347425780234831669151106099229950954839908314859678941691 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-1872842385008685153415939218500462619137660214558535004507608763163800639951321390990676471859 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH2) = N3.frac (-1872842385008685153415939218500462619137660214558535004507608763163800639951321390990676471859) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-1872842385008685153415939218500462619137660214558535004507608763163800639951321390990676471859 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH2)) = N3.frac (1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH2)) = q11EdgeS003G026082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P07AtanDown ^ 2) 1 4 q11EdgeS003G026082P07AtanH2 q11EdgeS003G026082P07AtanH1 q11EdgeS003G026082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2bf9db35838e4eaf : q11EdgeS003G026082P07AtanH0 = N3.frac (1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanH0_exact : hsum (-q11EdgeS003G026082P07AtanDown ^ 2) 0 6 = q11EdgeS003G026082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge8 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (-686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P07AtanH0 = N3.frac (1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2bf9db35838e4eaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P07AtanH1 = N3.frac (1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce13a84f19b740cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-686358245701158219049 : Int) * (1374837551860890391390250394836093673745886738960627820625421552528501256992102158115996606123981 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-943631090219315862516444453732842846553273904669591229541539303219280240335137760270948144848493433080963844849914069 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH1) = N3.frac (-943631090219315862516444453732842846553273904669591229541539303219280240335137760270948144848493433080963844849914069) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-943631090219315862516444453732842846553273904669591229541539303219280240335137760270948144848493433080963844849914069 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH1)) = N3.frac (1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P07AtanDown ^ 2)) * q11EdgeS003G026082P07AtanH1)) = q11EdgeS003G026082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P07AtanDown ^ 2) 0 5 q11EdgeS003G026082P07AtanH1 q11EdgeS003G026082P07AtanH0 q11EdgeS003G026082P07AtanH1_exact hBridge33
theorem q11EdgeS003G026082P07AtanP0_exact : (q11EdgeS003G026082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a481ecf417019dc1 : q11EdgeS003G026082P07AtanP1 = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanP1_exact : (q11EdgeS003G026082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P07AtanP1 = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a481ecf417019dc1
  have hBridge2 : q11EdgeS003G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge10 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (686358245701158219049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P07AtanP0 * (q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (686358245701158219049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (686358245701158219049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P07AtanP0 * (q11EdgeS003G026082P07AtanDown ^ 2)) = q11EdgeS003G026082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07AtanDown ^ 2) 0 q11EdgeS003G026082P07AtanP0 q11EdgeS003G026082P07AtanP1 q11EdgeS003G026082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fcba0d37f6f87dbf : q11EdgeS003G026082P07AtanP2 = N3.frac (471087641441971474879217266149965466464401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanP2_exact : (q11EdgeS003G026082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P07AtanP2 = N3.frac (471087641441971474879217266149965466464401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fcba0d37f6f87dbf
  have hBridge2 : q11EdgeS003G026082P07AtanP1 = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a481ecf417019dc1
  have hBridge3 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge10 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (686358245701158219049 : Int) * (686358245701158219049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (471087641441971474879217266149965466464401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P07AtanP1 * (q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (471087641441971474879217266149965466464401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471087641441971474879217266149965466464401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (471087641441971474879217266149965466464401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P07AtanP1 * (q11EdgeS003G026082P07AtanDown ^ 2)) = q11EdgeS003G026082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07AtanDown ^ 2) 1 q11EdgeS003G026082P07AtanP1 q11EdgeS003G026082P07AtanP2 q11EdgeS003G026082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bff69d3826499bde : q11EdgeS003G026082P07AtanP3 = N3.frac (323334887151607782527607755374160025089953044755276939918574649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanP3_exact : (q11EdgeS003G026082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P07AtanP3 = N3.frac (323334887151607782527607755374160025089953044755276939918574649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bff69d3826499bde
  have hBridge2 : q11EdgeS003G026082P07AtanP2 = N3.frac (471087641441971474879217266149965466464401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fcba0d37f6f87dbf
  have hBridge3 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge10 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (471087641441971474879217266149965466464401 : Int) * (686358245701158219049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (323334887151607782527607755374160025089953044755276939918574649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P07AtanP2 * (q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (323334887151607782527607755374160025089953044755276939918574649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323334887151607782527607755374160025089953044755276939918574649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (323334887151607782527607755374160025089953044755276939918574649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P07AtanP2 * (q11EdgeS003G026082P07AtanDown ^ 2)) = q11EdgeS003G026082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07AtanDown ^ 2) 2 q11EdgeS003G026082P07AtanP2 q11EdgeS003G026082P07AtanP3 q11EdgeS003G026082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3bdcb25adea127b5 : q11EdgeS003G026082P07AtanP4 = N3.frac (221923565919359480175621228281023346602482640757038967855128308227217380967400288801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanP4_exact : (q11EdgeS003G026082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P07AtanP4 = N3.frac (221923565919359480175621228281023346602482640757038967855128308227217380967400288801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3bdcb25adea127b5
  have hBridge2 : q11EdgeS003G026082P07AtanP3 = N3.frac (323334887151607782527607755374160025089953044755276939918574649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bff69d3826499bde
  have hBridge3 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge10 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323334887151607782527607755374160025089953044755276939918574649 : Int) * (686358245701158219049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (221923565919359480175621228281023346602482640757038967855128308227217380967400288801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P07AtanP3 * (q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (221923565919359480175621228281023346602482640757038967855128308227217380967400288801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221923565919359480175621228281023346602482640757038967855128308227217380967400288801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (221923565919359480175621228281023346602482640757038967855128308227217380967400288801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P07AtanP3 * (q11EdgeS003G026082P07AtanDown ^ 2)) = q11EdgeS003G026082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07AtanDown ^ 2) 3 q11EdgeS003G026082P07AtanP3 q11EdgeS003G026082P07AtanP4 q11EdgeS003G026082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_464e9dc7429a15a7 : q11EdgeS003G026082P07AtanP5 = N3.frac (152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanP5_exact : (q11EdgeS003G026082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P07AtanP5 = N3.frac (152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_464e9dc7429a15a7
  have hBridge2 : q11EdgeS003G026082P07AtanP4 = N3.frac (221923565919359480175621228281023346602482640757038967855128308227217380967400288801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3bdcb25adea127b5
  have hBridge3 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge10 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221923565919359480175621228281023346602482640757038967855128308227217380967400288801 : Int) * (686358245701158219049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P07AtanP4 * (q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P07AtanP4 * (q11EdgeS003G026082P07AtanDown ^ 2)) = q11EdgeS003G026082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07AtanDown ^ 2) 4 q11EdgeS003G026082P07AtanP4 q11EdgeS003G026082P07AtanP5 q11EdgeS003G026082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d145967c387426c4 : q11EdgeS003G026082P07AtanP6 = N3.frac (104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanP6_exact : (q11EdgeS003G026082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P07AtanP6 = N3.frac (104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d145967c387426c4
  have hBridge2 : q11EdgeS003G026082P07AtanP5 = N3.frac (152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_464e9dc7429a15a7
  have hBridge3 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26198439757 : Int) * (26198439757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (686358245701158219049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P07AtanDown ^ 2) = (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanDown) := pow_two q11EdgeS003G026082P07AtanDown
  have hBridge10 : (q11EdgeS003G026082P07AtanDown ^ 2) = N3.frac (686358245701158219049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152319069384156916582473123498460553146826899339953310728801183696646906872261337702028049468197419570249 : Int) * (686358245701158219049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P07AtanP5 * (q11EdgeS003G026082P07AtanDown ^ 2)) = N3.frac (104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P07AtanP5 * (q11EdgeS003G026082P07AtanDown ^ 2)) = q11EdgeS003G026082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P07AtanDown ^ 2) 5 q11EdgeS003G026082P07AtanP5 q11EdgeS003G026082P07AtanP6 q11EdgeS003G026082P07AtanP5_exact hBridge19
def q11EdgeS003G026082P07AtanSeries : QI := ⟨((128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029 : Rat) / (6435 * 2 ^ 507)), ((128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G026082P07AtanShifted : QI := ⟨((75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221 : Rat) / (613689422607421875 * 2 ^ 507)), ((75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G026082P07AtanPositive : QI := ⟨((328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133 : Rat) / (613689422607421875 * 2 ^ 507)), ((328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G026082P07AtanValue : QI := ⟨((43918583373 : Rat) / 34359738368), ((702697333969 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7b7b65c8ca410221 : q11EdgeS003G026082P07AtanSeries.lo = N3.frac (128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2603e3369b30556 : q11EdgeS003G026082P07AtanSeries.hi = N3.frac (128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanSeries_exact : atser q11EdgeS003G026082P07AtanRatio = q11EdgeS003G026082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P07AtanRatio q11EdgeS003G026082P07AtanDown q11EdgeS003G026082P07AtanUp q11EdgeS003G026082P07AtanH0 q11EdgeS003G026082P07AtanP6 q11EdgeS003G026082P07AtanSeries
    q11EdgeS003G026082P07AtanDown_exact q11EdgeS003G026082P07AtanUp_exact q11EdgeS003G026082P07AtanH0_exact q11EdgeS003G026082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P07AtanDown = N3.frac (26198439757) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G026082P07AtanUp = N3.frac (52396879515) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082P07AtanH0 = N3.frac (1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2bf9db35838e4eaf
  have hBridge7 : q11EdgeS003G026082P07AtanP6 = N3.frac (104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d145967c387426c4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (26198439757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26198439757 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G026082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (26198439757 : Int) * (1247311925211557785582483545918816842498372866183675759211060395743285185480696494409333006809905634067673010888070016811 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (32677626330842686125707018332197866260910578905236451874512203625969036169086598195183998077460983504976818236925907405420960754927 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanH0) = N3.frac (32677626330842686125707018332197866260910578905236451874512203625969036169086598195183998077460983504976818236925907405420960754927) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26198439757 : Int) * (104545449249342939486754175651393756259674171687370574080448108357370725577067770422065623456217509610329332123218207785473201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2738927654027411871977025770271235556455015435400453022781125438365185180946189044108792699618360552614781552560177117633228036136452157 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanP6) = N3.frac (2738927654027411871977025770271235556455015435400453022781125438365185180946189044108792699618360552614781552560177117633228036136452157) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2738927654027411871977025770271235556455015435400453022781125438365185180946189044108792699618360552614781552560177117633228036136452157 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2738927654027411871977025770271235556455015435400453022781125438365185180946189044108792699618360552614781552560177117633228036136452157 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanP6) / (13 : Rat)) = N3.frac (2738927654027411871977025770271235556455015435400453022781125438365185180946189044108792699618360552614781552560177117633228036136452157) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((32677626330842686125707018332197866260910578905236451874512203625969036169086598195183998077460983504976818236925907405420960754927 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2738927654027411871977025770271235556455015435400453022781125438365185180946189044108792699618360552614781552560177117633228036136452157 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanH0) - ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanP6) / (13 : Rat))) = N3.frac (128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((32677626330842686125707018332197866260910578905236451874512203625969036169086598195183998077460983504976818236925907405420960754927 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2738927654027411871977025770271235556455015435400453022781125438365185180946189044108792699618360552614781552560177117633228036136452157 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (128390685133992392165998745175174536205424033920145497117560385646533196135631637720486982319682017359037539480662282716262496763632576860947818060244137459 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanH0) + ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanP6) / (13 : Rat))) = N3.frac (128390685133992392165998745175174536205424033920145497117560385646533196135631637720486982319682017359037539480662282716262496763632576860947818060244137459) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52396879515 : Int) * 549755813888 - (26198439757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G026082P07AtanUp - q11EdgeS003G026082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((128390685133992392165998745175174536205424033920145497117560385646533196135631637720486982319682017359037539480662282716262496763632576860947818060244137459 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanH0) + ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P07AtanUp - q11EdgeS003G026082P07AtanDown)) = N3.frac (128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G026082P07AtanSeries.lo = N3.frac (128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b7b65c8ca410221
  have hBridge52 : q11EdgeS003G026082P07AtanSeries.hi = N3.frac (128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2603e3369b30556
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanH0) - ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanP6) / (13 : Rat))) = q11EdgeS003G026082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanH0) + ((q11EdgeS003G026082P07AtanDown * q11EdgeS003G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P07AtanUp - q11EdgeS003G026082P07AtanDown)) = q11EdgeS003G026082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f08eb1cf097a18ec : q11EdgeS003G026082P07AtanShifted.lo = N3.frac (75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af50908fd46b62ed : q11EdgeS003G026082P07AtanShifted.hi = N3.frac (75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanShifted_exact : atanS q11EdgeS003G026082P07AtanReduced = q11EdgeS003G026082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P07AtanReduced q11EdgeS003G026082P07AtanRatio q11EdgeS003G026082P07AtanIndex q11EdgeS003G026082P07AtanSeries q11EdgeS003G026082P07AtanShifted
    q11EdgeS003G026082P07AtanIndex_exact q11EdgeS003G026082P07AtanRatio_exact q11EdgeS003G026082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P07AtanSeries.lo = N3.frac (128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b7b65c8ca410221
  have hBridge9 : q11EdgeS003G026082P07AtanSeries.hi = N3.frac (128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2603e3369b30556
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (128390685133992389454460367688036782948168521351622296227095104600084703582317453738953653182954863691332766858485335627628759729057230404052062285156502029 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P07AtanSeries.lo) = N3.frac (75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (128390685136444595769671036436031540377020594610757341483777315499533522678013140056827948111365875973931774201660022743333572400636020186569915242366449139 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P07AtanSeries.hi) = N3.frac (75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P07AtanShifted.lo = N3.frac (75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f08eb1cf097a18ec
  have hBridge21 : q11EdgeS003G026082P07AtanShifted.hi = N3.frac (75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af50908fd46b62ed
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P07AtanSeries.lo) = q11EdgeS003G026082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P07AtanSeries.hi) = q11EdgeS003G026082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8c7ce788750acb67 : q11EdgeS003G026082P07AtanPositive.lo = N3.frac (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36af96cb43788eb2 : q11EdgeS003G026082P07AtanPositive.hi = N3.frac (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P07AtanPositive_exact : atanP q11EdgeS003G026082P07AtanMagnitude = q11EdgeS003G026082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P07AtanMagnitude q11EdgeS003G026082P07AtanReduced q11EdgeS003G026082P07AtanShifted q11EdgeS003G026082P07AtanPositive
    q11EdgeS003G026082P07AtanReduced_exact q11EdgeS003G026082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P07AtanMagnitude = N3.frac (48714108285923700923) (14674813423437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14674813423437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14674813423437499999 rfl
  have hInt7 : (1 : Int) * 14674813423437500000 < (48714108285923700923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34039294862486200922 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P07AtanShifted.lo = N3.frac (75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f08eb1cf097a18ec
  have hBridge24 : q11EdgeS003G026082P07AtanShifted.hi = N3.frac (75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af50908fd46b62ed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (75236188716385870506462817487579449202115834842135629820339587011106432123319229940045618699055658497705810383697084253590580804358694085666841083444400296524953926661507 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P07AtanShifted.hi) = N3.frac (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (75236188716152009887813990745424512821745027057282556795963879543033700885211655364047203524642338246495453560494122466554743882710366530859598013132531927317540130884221 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P07AtanShifted.lo) = N3.frac (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P07AtanPositive.lo = N3.frac (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c7ce788750acb67
  have hBridge46 : q11EdgeS003G026082P07AtanPositive.hi = N3.frac (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36af96cb43788eb2
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P07AtanShifted.hi) = q11EdgeS003G026082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P07AtanShifted.lo) = q11EdgeS003G026082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P07AtanValue_exact : atanI q11EdgeS003G026082P07AtanArgument = q11EdgeS003G026082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P07AtanArgument q11EdgeS003G026082P07AtanMagnitude q11EdgeS003G026082P07AtanPositive q11EdgeS003G026082P07AtanValue
    q11EdgeS003G026082P07AtanMagnitude_exact q11EdgeS003G026082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P07AtanArgument = N3.frac (48714108285923700923) (14674813423437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14674813423437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14674813423437499999 rfl
  have hInt7 : (0 : Int) * 14674813423437500000 ≤ (48714108285923700923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48714108285923700923 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P07AtanPositive.lo = N3.frac (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c7ce788750acb67
  have hBridge10 : q11EdgeS003G026082P07AtanPositive.hi = N3.frac (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36af96cb43788eb2
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1405394667936 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 74114021235292999632644882014818454841847871330974733609613793449454331255977595618615616465758556228243195646462526995367943240215121536728951994213107423147272551006208 rfl
  have hInt13 : (328666102342146790800264453506167036165654687164210745700861974210165490905850371981839948190242042246690758150026637398373516842469781350422440654463923924727224500587133 : Int) * 1099511627776 < ((1405394667936 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183018163357134648481794518608785067430052660484053610144353247000968288127128858979453756631375150452249429016145493719284315620536495947379557222554892576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P07AtanPositive.lo) = N3.frac (1405394667936) 1099511627776 := root129_rdn_cert (1405394667936 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1405394667938 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 74114307539738358671673771475516307112602948843197951273404476071362791239688682161240272846786995622434053432878270490483025480613345975020504670420448891136250147241983 rfl
  have hInt17 : (328666102342380651420198941171284110786597691952181836336597184337313363862727781760090476461570894770891461838715267718811816887431149008802945019079550381355180842448259 : Int) * 1099511627776 ≤ (1405394667938 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183017877052689289442765629148087215159297582971830392480562564379059828143417772436829100250346711058058571229729750224169233380138271509088004546347551108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G026082P07AtanPositive.hi) = N3.frac (1405394667938) 1099511627776 := root129_rup_cert (1405394667938 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P07AtanValue.lo = N3.frac (43918583373) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G026082P07AtanValue.hi = N3.frac (702697333969) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1405394667936 : Int) * 34359738368 = (43918583373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P07AtanPositive.lo) = q11EdgeS003G026082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1405394667938 : Int) * 549755813888 = (702697333969 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P07AtanPositive.hi) = q11EdgeS003G026082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P07 : EV := ⟨⟨((-503748034365 : Rat) / 1099511627776), ((-503748034361 : Rat) / 1099511627776)⟩, ⟨((522665475481 : Rat) / 2199023255552), ((522665475485 : Rat) / 2199023255552)⟩, ⟨((43918583373 : Rat) / 34359738368), ((702697333969 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G026082P07AtU_exact : edge q11EdgeS003G026082P07U q11EdgeS003G026082Y = q11EdgeS003G026082P07 := by
  refine q11Edge082_exact q11EdgeS003G026082P07U q11EdgeS003G026082Y q11EdgeS003G026082P07LogArgument q11EdgeS003G026082P07AtanArgument q11EdgeS003G026082P07LogValue q11EdgeS003G026082P07AtanValue q11EdgeS003G026082P07
    q11EdgeS003G026082P07LogArgument_exact q11EdgeS003G026082P07AtanArgument_exact q11EdgeS003G026082P07LogValue_exact q11EdgeS003G026082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P07U = N3.frac (48714108285923700923) (40113769772644525625) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (40113769772644525625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40113769772644525624 rfl
  have hInt18 : (0 : Int) * 40113769772644525625 ≤ (48714108285923700923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48714108285923700923 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P07LogValue.lo = N3.frac (522665475481) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G026082P07LogValue.hi = N3.frac (522665475485) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (522665475481 : Int) * (2199023255552 : Int) = (522665475481 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.lo) = N3.frac (522665475481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (522665475485 : Int) * (2199023255552 : Int) = (522665475485 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.hi) = N3.frac (522665475485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P07AtanValue.lo = N3.frac (43918583373) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G026082P07AtanValue.hi = N3.frac (702697333969) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((522665475481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1676357780071 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1676357780071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (40113769772644525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48714108285923700923 : Int) * (-1676357780071 : Int) * (88211112597904175612318187520000 : Int) = (-81662274424329362216964813705533 : Int) * 40113769772644525625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.lo) - (1 : Rat))) = N3.frac (-81662274424329362216964813705533) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (68914931717112637197123584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (43918583373 : Int) * (68914931717112637197123584 : Int) = (32224850841022969800234375 : Int) * 64182031636231241 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P07AtanValue.lo) = N3.frac (32224850841022969800234375) (68914931717112637197123584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (68914931717112637197123584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-81662274424329362216964813705533 : Int) * 68914931717112637197123584 + (32224850841022969800234375 : Int) * 88211112597904175612318187520000) * (88211112597904175612318187520000 : Int) = (-40414465347819960872664813705533 : Int) * 88211112597904175612318187520000 * 68914931717112637197123584 := rfl
  have hBridge57 : ((q11EdgeS003G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P07AtanValue.lo)) = N3.frac (-40414465347819960872664813705533) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((522665475485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1676357780067 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1676357780067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (40113769772644525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (48714108285923700923 : Int) * (-1676357780067 : Int) * (88211112597904175612318187520000 : Int) = (-81662274424134505783821118901841 : Int) * 40113769772644525625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.hi) - (1 : Rat))) = N3.frac (-81662274424134505783821118901841) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (702697333969 : Int) * (1102638907473802195153977344 : Int) = (515597613457101257474921875 : Int) * 64182031636231241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P07AtanValue.hi) = N3.frac (515597613457101257474921875) (1102638907473802195153977344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81662274424134505783821118901841 : Int) * 1102638907473802195153977344 + (515597613457101257474921875 : Int) * 88211112597904175612318187520000) * (88211112597904175612318187520000 : Int) = (-40414465347566405185827368901841 : Int) * 88211112597904175612318187520000 * 1102638907473802195153977344 := rfl
  have hBridge77 : ((q11EdgeS003G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P07AtanValue.hi)) = N3.frac (-40414465347566405185827368901841) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88211112597904175612318187520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-503748034365 : Int) * 88211112597904175612318187520000 ≤ (-40414465347819960872664813705533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65645891242738463929090957115392 rfl
  have hInt80 : (-40414465347819960872664813705533 : Int) * 1099511627776 < ((-503748034365 : Int)+1) * 88211112597904175612318187520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22565221355165711683227230404607 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P07AtanValue.lo))) = N3.frac (-503748034365) 1099511627776 := root129_rdn_cert (-503748034365 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88211112597904175612318187520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-503748034361 : Int)-1) * 88211112597904175612318187520000 < (-40414465347566405185827368901841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79799979415526570708080089104383 rfl
  have hInt84 : (-40414465347566405185827368901841 : Int) * 1099511627776 ≤ (-503748034361 : Int) * 88211112597904175612318187520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8411133182377604904238098415616 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P07AtanValue.hi))) = N3.frac (-503748034361) 1099511627776 := root129_rup_cert (-503748034361 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P07.g.lo = N3.frac (-503748034365) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-503748034365 : Int) * 1099511627776 = (-503748034365 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P07AtanValue.lo))) = q11EdgeS003G026082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P07.g.hi = N3.frac (-503748034361) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-503748034361 : Int) * 1099511627776 = (-503748034361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P07AtanValue.hi))) = q11EdgeS003G026082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P07.l.lo = N3.frac (522665475481) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (522665475481 : Int) * 2199023255552 = (522665475481 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.lo) = q11EdgeS003G026082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P07.l.hi = N3.frac (522665475485) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (522665475485 : Int) * 2199023255552 = (522665475485 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P07LogValue.hi) = q11EdgeS003G026082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P07.a.lo = N3.frac (43918583373) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (43918583373 : Int) * 34359738368 = (43918583373 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G026082P07AtanValue.lo = q11EdgeS003G026082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P07.a.hi = N3.frac (702697333969) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (702697333969 : Int) * 549755813888 = (702697333969 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G026082P07AtanValue.hi = q11EdgeS003G026082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P07_exact : edge (q11EdgeS003G026082X - pinnedEdge 7) q11EdgeS003G026082Y = q11EdgeS003G026082P07 := by
  rw [q11EdgeS003G026082P07U_exact]
  exact q11EdgeS003G026082P07AtU_exact

end Li2Lean.P0.Q11Data
end
