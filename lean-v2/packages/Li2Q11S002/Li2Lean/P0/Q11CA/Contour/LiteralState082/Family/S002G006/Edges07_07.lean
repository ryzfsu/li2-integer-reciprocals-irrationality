/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G006.Coordinates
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
def q11EdgeS002G006082P07U : Rat := ((199339148212877466043 : Rat) / 156939775554518925625)
def q11EdgeS002G006082P07LogArgument : Rat := ((40301291632962513506335183901888618077849 : Rat) / 24630093151102776149149707626304281640625)
def q11EdgeS002G006082P07AtanArgument : Rat := ((199339148212877466043 : Rat) / 23773843246875000000)
theorem q11EdgeS002G006082P07U_exact : q11EdgeS002G006082X - pinnedEdge 7 = q11EdgeS002G006082P07U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156939775554518925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (36 : Int) * 1255518204436151405000) * (156939775554518925625 : Int) = (199339148212877466043 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 7) = N3.frac (199339148212877466043) (156939775554518925625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P07U = N3.frac (199339148212877466043) (156939775554518925625) := rfl
  have hInt9 : (156939775554518925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156939775554518925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199339148212877466043 : Int) * 156939775554518925625 = (199339148212877466043 : Int) * 156939775554518925625 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 7) = q11EdgeS002G006082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P07LogArgument_exact : q11EdgeS002G006082P07U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P07LogArgument := by
  have hBridge1 : q11EdgeS002G006082P07U = N3.frac (199339148212877466043) (156939775554518925625) := rfl
  have hInt2 : (156939775554518925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156939775554518925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199339148212877466043 : Int) * (199339148212877466043 : Int) * (24630093151102776149149707626304281640625 : Int) = (39736096010235529464137918276888618077849 : Int) * 156939775554518925625 * 156939775554518925625 := rfl
  have hBridge6 : (q11EdgeS002G006082P07U * q11EdgeS002G006082P07U) = N3.frac (39736096010235529464137918276888618077849) (24630093151102776149149707626304281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07U ^ 2) = (q11EdgeS002G006082P07U * q11EdgeS002G006082P07U) := pow_two q11EdgeS002G006082P07U
  have hBridge8 : (q11EdgeS002G006082P07U ^ 2) = N3.frac (39736096010235529464137918276888618077849) (24630093151102776149149707626304281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt10 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38038149195000000 : Int) * (38038149195000000 : Int) * (63053038466823106941823251523338961 : Int) = (1446900794181079148025000000000000 : Int) * 251103640887230281 * 251103640887230281 := rfl
  have hBridge14 : (q11EdgeS002G006082Y * q11EdgeS002G006082Y) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G006082Y ^ 2) = (q11EdgeS002G006082Y * q11EdgeS002G006082Y) := pow_two q11EdgeS002G006082Y
  have hBridge16 : (q11EdgeS002G006082Y ^ 2) = N3.frac (1446900794181079148025000000000000) (63053038466823106941823251523338961) := hBridge15.trans hBridge14
  have hInt17 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63053038466823106941823251523338961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39736096010235529464137918276888618077849 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 24630093151102776149149707626304281640625) * (24630093151102776149149707626304281640625 : Int) = (40301291632962513506335183901888618077849 : Int) * 24630093151102776149149707626304281640625 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P07U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (40301291632962513506335183901888618077849) (24630093151102776149149707626304281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P07LogArgument = N3.frac (40301291632962513506335183901888618077849) (24630093151102776149149707626304281640625) := rfl
  have hInt23 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40301291632962513506335183901888618077849 : Int) * 24630093151102776149149707626304281640625 = (40301291632962513506335183901888618077849 : Int) * 24630093151102776149149707626304281640625 := rfl
  have hBridge26 : ((q11EdgeS002G006082P07U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P07AtanArgument_exact : q11EdgeS002G006082P07U / q11EdgeS002G006082Y = q11EdgeS002G006082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P07U = N3.frac (199339148212877466043) (156939775554518925625) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (156939775554518925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23773843246875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199339148212877466043 : Int) * 251103640887230281 * (23773843246875000000 : Int) = (199339148212877466043 : Int) * 156939775554518925625 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P07U / q11EdgeS002G006082Y) = N3.frac (199339148212877466043) (23773843246875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P07AtanArgument = N3.frac (199339148212877466043) (23773843246875000000) := rfl
  have hInt10 : (23773843246875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23773843246875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199339148212877466043 : Int) * 23773843246875000000 = (199339148212877466043 : Int) * 23773843246875000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P07U / q11EdgeS002G006082Y) = q11EdgeS002G006082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P07LogK : Int := 1
def q11EdgeS002G006082P07LogDown : Rat := ((899544684889 : Rat) / 1099511627776)
def q11EdgeS002G006082P07LogUp : Rat := ((449772342445 : Rat) / 549755813888)
def q11EdgeS002G006082P07LogY : Rat := ((-199966942887 : Rat) / 1999056312665)
theorem q11EdgeS002G006082P07LogK_exact : logRed q11EdgeS002G006082P07LogArgument = q11EdgeS002G006082P07LogK := by
  have hBridge1 : q11EdgeS002G006082P07LogArgument = N3.frac (40301291632962513506335183901888618077849) (24630093151102776149149707626304281640625) := rfl
  have hInt2 : (24630093151102776149149707626304281640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4984590650720298984823820877601854205899 : Int) * 40301291632962513506335183901888618077849 + (-8156097512632541800493283760735086462962 : Int) * 24630093151102776149149707626304281640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P07LogArgument.num = (40301291632962513506335183901888618077849 : Int) ∧ q11EdgeS002G006082P07LogArgument.den = (24630093151102776149149707626304281640625 : Nat) := N3.canonical hInt2 (4984590650720298984823820877601854205899) (-8156097512632541800493283760735086462962) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40301291632962513506335183901888618077849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40301291632962513506335183901888618077849 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40301291632962513506335183901888618077849 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24630093151102776149149707626304281640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24630093151102776149149707626304281640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24630093151102776149149707626304281640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40301291632962513506335183901888618077849 : Int) * 1 * (24630093151102776149149707626304281640625 : Int) = (40301291632962513506335183901888618077849 : Int) * 24630093151102776149149707626304281640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P07LogArgument / pow2z (0 : Int)) = N3.frac (40301291632962513506335183901888618077849) (24630093151102776149149707626304281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24630093151102776149149707626304281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24630093151102776149149707626304281640624 rfl
  have hInt41 : (4 : Int) * 24630093151102776149149707626304281640625 < (40301291632962513506335183901888618077849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22383502294476435922406721200448727671046 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G006082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40301291632962513506335183901888618077849 : Int) - (Nat.log2 24630093151102776149149707626304281640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G006082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G006082P07LogDown_exact : rdn (q11EdgeS002G006082P07LogArgument / pow2z q11EdgeS002G006082P07LogK) = q11EdgeS002G006082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogArgument = N3.frac (40301291632962513506335183901888618077849) (24630093151102776149149707626304281640625) := rfl
  have hInt10 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49260186302205552298299415252608563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40301291632962513506335183901888618077849 : Int) * 1 * (49260186302205552298299415252608563281250 : Int) = (40301291632962513506335183901888618077849 : Int) * 24630093151102776149149707626304281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P07LogArgument / pow2z q11EdgeS002G006082P07LogK) = N3.frac (40301291632962513506335183901888618077849) (49260186302205552298299415252608563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49260186302205552298299415252608563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899544684889 : Int) * 49260186302205552298299415252608563281250 ≤ (40301291632962513506335183901888618077849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42974694659026116245135151327887146702574 rfl
  have hInt18 : (40301291632962513506335183901888618077849 : Int) * 1099511627776 < ((899544684889 : Int)+1) * 49260186302205552298299415252608563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6285491643179436053164263924721416578675 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P07LogArgument / pow2z q11EdgeS002G006082P07LogK)) = N3.frac (899544684889) 1099511627776 := root129_rdn_cert (899544684889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P07LogDown = N3.frac (899544684889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899544684889 : Int) * 1099511627776 = (899544684889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P07LogArgument / pow2z q11EdgeS002G006082P07LogK)) = q11EdgeS002G006082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P07LogUp_exact : rup (q11EdgeS002G006082P07LogArgument / pow2z q11EdgeS002G006082P07LogK) = q11EdgeS002G006082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogArgument = N3.frac (40301291632962513506335183901888618077849) (24630093151102776149149707626304281640625) := rfl
  have hInt10 : (24630093151102776149149707626304281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49260186302205552298299415252608563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40301291632962513506335183901888618077849 : Int) * 1 * (49260186302205552298299415252608563281250 : Int) = (40301291632962513506335183901888618077849 : Int) * 24630093151102776149149707626304281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P07LogArgument / pow2z q11EdgeS002G006082P07LogK) = N3.frac (40301291632962513506335183901888618077849) (49260186302205552298299415252608563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49260186302205552298299415252608563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899544684890 : Int)-1) * 49260186302205552298299415252608563281250 < (40301291632962513506335183901888618077849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42974694659026116245135151327887146702573 rfl
  have hInt18 : (40301291632962513506335183901888618077849 : Int) * 1099511627776 ≤ (899544684890 : Int) * 49260186302205552298299415252608563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6285491643179436053164263924721416578676 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P07LogArgument / pow2z q11EdgeS002G006082P07LogK)) = N3.frac (899544684890) 1099511627776 := root129_rup_cert (899544684890 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P07LogUp = N3.frac (449772342445) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899544684890 : Int) * 549755813888 = (449772342445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P07LogArgument / pow2z q11EdgeS002G006082P07LogK)) = q11EdgeS002G006082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P07LogY_exact : logCoordinate q11EdgeS002G006082P07LogDown = q11EdgeS002G006082P07LogY := by
  have hBridge1 : q11EdgeS002G006082P07LogDown = N3.frac (899544684889) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((899544684889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199966942887 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P07LogDown - (1 : Rat)) = N3.frac (-199966942887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((899544684889 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999056312665 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P07LogDown + (1 : Rat)) = N3.frac (1999056312665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199966942887 : Int) * 1099511627776 * (1999056312665 : Int) = (-199966942887 : Int) * 1099511627776 * (1999056312665 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P07LogDown - (1 : Rat)) / (q11EdgeS002G006082P07LogDown + (1 : Rat))) = N3.frac (-199966942887) (1999056312665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P07LogDown = ((q11EdgeS002G006082P07LogDown - (1 : Rat)) / (q11EdgeS002G006082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P07LogDown = N3.frac (-199966942887) (1999056312665) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt23 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199966942887 : Int) * 1999056312665 = (-199966942887 : Int) * 1999056312665 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P07LogDown = q11EdgeS002G006082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P07LogH0 : Rat := ((78740082093203596158113163934697253351818941483319355224680555264609635801163011907833923816629654418909181099444564712507868 : Rat) / 78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125)
def q11EdgeS002G006082P07LogH1 : Rat := ((19756462742999171325872211912697788817451223733998303298067342257639270227896815658512019986672167341 : Rat) / 58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375)
def q11EdgeS002G006082P07LogH2 : Rat := ((989892509612488043196201531441675765402330656948298871857974298739107198688 : Rat) / 4914064973375464678330272215213024892541177304727526739648529062091540828125)
def q11EdgeS002G006082P07LogH3 : Rat := ((177046395024956748609624097703024596309084915344727 : Rat) / 1229676399617549620641278180996016509306650791198125)
def q11EdgeS002G006082P07LogH4 : Rat := ((44318368557491803112477396 : Rat) / 395626387979372837700820275)
def q11EdgeS002G006082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P07LogP1 : Rat := ((39986778247572719894769 : Rat) / 3996226141205786239402225)
def q11EdgeS002G006082P07LogP2 : Rat := ((1598942434620554839868874364657750214433563361 : Rat) / 15969823371656488579756859493454759861125334950625)
def q11EdgeS002G006082P07LogP3 : Rat := ((63936556563806168112836846607406567246356865265841685760053613958609 : Rat) / 63819025628252788030263275522247076526508796165292555060370507299890140625)
def q11EdgeS002G006082P07LogP4 : Rat := ((2556616909230307288565924744216817714358625073860601218269595073672553391148595696001616321 : Rat) / 255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625)
def q11EdgeS002G006082P07LogP5 : Rat := ((102230873413387050366772499002581095768506757742965383957673311655730456032992734302017414204459141300417032924849 : Rat) / 1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625)
def q11EdgeS002G006082P07LogP6 : Rat := ((4087883265236785599261009926036164205612471170816834933991510457898062491997013470232004646507648591879398429443769723872237727565214881 : Rat) / 4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625)
theorem q11EdgeS002G006082P07LogH6_exact : hsum (q11EdgeS002G006082P07LogY ^ 2) 6 0 = q11EdgeS002G006082P07LogH6 := by
  have hBridge1 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt2 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge6 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge8 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P07LogH5_exact : hsum (q11EdgeS002G006082P07LogY ^ 2) 5 1 = q11EdgeS002G006082P07LogH5 := by
  have hBridge1 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt2 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge6 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge8 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39986778247572719894769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3996226141205786239402225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH6)) = q11EdgeS002G006082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 5 0 q11EdgeS002G006082P07LogH6 q11EdgeS002G006082P07LogH5 q11EdgeS002G006082P07LogH6_exact hBridge32
theorem q11EdgeS002G006082P07LogH4_exact : hsum (q11EdgeS002G006082P07LogY ^ 2) 4 2 = q11EdgeS002G006082P07LogH4 := by
  have hBridge1 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt2 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge6 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge8 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogH4 = N3.frac (44318368557491803112477396) (395626387979372837700820275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43958487553263648633424475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39986778247572719894769 : Int) * (1 : Int) * (43958487553263648633424475 : Int) = (39986778247572719894769 : Int) * 3996226141205786239402225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH5) = N3.frac (39986778247572719894769) (43958487553263648633424475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43958487553263648633424475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395626387979372837700820275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43958487553263648633424475 + (39986778247572719894769 : Int) * 9) * (395626387979372837700820275 : Int) = (44318368557491803112477396 : Int) * 9 * 43958487553263648633424475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH5)) = N3.frac (44318368557491803112477396) (395626387979372837700820275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395626387979372837700820275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395626387979372837700820275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44318368557491803112477396 : Int) * 395626387979372837700820275 = (44318368557491803112477396 : Int) * 395626387979372837700820275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH5)) = q11EdgeS002G006082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 4 1 q11EdgeS002G006082P07LogH5 q11EdgeS002G006082P07LogH4 q11EdgeS002G006082P07LogH5_exact hBridge32
theorem q11EdgeS002G006082P07LogH3_exact : hsum (q11EdgeS002G006082P07LogY ^ 2) 3 3 = q11EdgeS002G006082P07LogH3 := by
  have hBridge1 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt2 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge6 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge8 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogH3 = N3.frac (177046395024956748609624097703024596309084915344727) (1229676399617549620641278180996016509306650791198125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P07LogH4 = N3.frac (44318368557491803112477396) (395626387979372837700820275) := rfl
  have hInt19 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395626387979372837700820275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175668057088221374377325454428002358472378684456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39986778247572719894769 : Int) * (44318368557491803112477396 : Int) * (175668057088221374377325454428002358472378684456875 : Int) = (196905419533624890328377610717462548100890126836 : Int) * 3996226141205786239402225 * 395626387979372837700820275 := rfl
  have hBridge23 : ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH4) = N3.frac (196905419533624890328377610717462548100890126836) (175668057088221374377325454428002358472378684456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175668057088221374377325454428002358472378684456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1229676399617549620641278180996016509306650791198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175668057088221374377325454428002358472378684456875 + (196905419533624890328377610717462548100890126836 : Int) * 7) * (1229676399617549620641278180996016509306650791198125 : Int) = (177046395024956748609624097703024596309084915344727 : Int) * 7 * 175668057088221374377325454428002358472378684456875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH4)) = N3.frac (177046395024956748609624097703024596309084915344727) (1229676399617549620641278180996016509306650791198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1229676399617549620641278180996016509306650791198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1229676399617549620641278180996016509306650791198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177046395024956748609624097703024596309084915344727 : Int) * 1229676399617549620641278180996016509306650791198125 = (177046395024956748609624097703024596309084915344727 : Int) * 1229676399617549620641278180996016509306650791198125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH4)) = q11EdgeS002G006082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 3 2 q11EdgeS002G006082P07LogH4 q11EdgeS002G006082P07LogH3 q11EdgeS002G006082P07LogH4_exact hBridge32
theorem q11EdgeS002G006082P07LogH2_exact : hsum (q11EdgeS002G006082P07LogY ^ 2) 2 4 = q11EdgeS002G006082P07LogH2 := by
  have hBridge1 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt2 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge6 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge8 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogH2 = N3.frac (989892509612488043196201531441675765402330656948298871857974298739107198688) (4914064973375464678330272215213024892541177304727526739648529062091540828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P07LogH3 = N3.frac (177046395024956748609624097703024596309084915344727) (1229676399617549620641278180996016509306650791198125) := rfl
  have hInt19 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1229676399617549620641278180996016509306650791198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4914064973375464678330272215213024892541177304727526739648529062091540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39986778247572719894769 : Int) * (177046395024956748609624097703024596309084915344727 : Int) * (4914064973375464678330272215213024892541177304727526739648529062091540828125 : Int) = (7079514937395107530147088399070786894095196002793523928268486320799033063 : Int) * 3996226141205786239402225 * 1229676399617549620641278180996016509306650791198125 := rfl
  have hBridge23 : ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH3) = N3.frac (7079514937395107530147088399070786894095196002793523928268486320799033063) (4914064973375464678330272215213024892541177304727526739648529062091540828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4914064973375464678330272215213024892541177304727526739648529062091540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4914064973375464678330272215213024892541177304727526739648529062091540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4914064973375464678330272215213024892541177304727526739648529062091540828125 + (7079514937395107530147088399070786894095196002793523928268486320799033063 : Int) * 5) * (4914064973375464678330272215213024892541177304727526739648529062091540828125 : Int) = (989892509612488043196201531441675765402330656948298871857974298739107198688 : Int) * 5 * 4914064973375464678330272215213024892541177304727526739648529062091540828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH3)) = N3.frac (989892509612488043196201531441675765402330656948298871857974298739107198688) (4914064973375464678330272215213024892541177304727526739648529062091540828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4914064973375464678330272215213024892541177304727526739648529062091540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4914064973375464678330272215213024892541177304727526739648529062091540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (989892509612488043196201531441675765402330656948298871857974298739107198688 : Int) * 4914064973375464678330272215213024892541177304727526739648529062091540828125 = (989892509612488043196201531441675765402330656948298871857974298739107198688 : Int) * 4914064973375464678330272215213024892541177304727526739648529062091540828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH3)) = q11EdgeS002G006082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 2 3 q11EdgeS002G006082P07LogH3 q11EdgeS002G006082P07LogH2 q11EdgeS002G006082P07LogH3_exact hBridge32
theorem q11EdgeS002G006082P07LogH1_exact : hsum (q11EdgeS002G006082P07LogY ^ 2) 1 5 = q11EdgeS002G006082P07LogH1 := by
  have hBridge1 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt2 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge6 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge8 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogH1 = N3.frac (19756462742999171325872211912697788817451223733998303298067342257639270227896815658512019986672167341) (58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P07LogH2 = N3.frac (989892509612488043196201531441675765402330656948298871857974298739107198688) (4914064973375464678330272215213024892541177304727526739648529062091540828125) := rfl
  have hInt19 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4914064973375464678330272215213024892541177304727526739648529062091540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19637714906186747906614721853027145758513049382281552206834362679046660012747058278359559181467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39986778247572719894769 : Int) * (989892509612488043196201531441675765402330656948298871857974298739107198688 : Int) * (19637714906186747906614721853027145758513049382281552206834362679046660012747058278359559181467578125 : Int) = (39582612270807806419163353223547686312724783905583697077659859530870071716585793384153601734863072 : Int) * 3996226141205786239402225 * 4914064973375464678330272215213024892541177304727526739648529062091540828125 := rfl
  have hBridge23 : ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH2) = N3.frac (39582612270807806419163353223547686312724783905583697077659859530870071716585793384153601734863072) (19637714906186747906614721853027145758513049382281552206834362679046660012747058278359559181467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19637714906186747906614721853027145758513049382281552206834362679046660012747058278359559181467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19637714906186747906614721853027145758513049382281552206834362679046660012747058278359559181467578125 + (39582612270807806419163353223547686312724783905583697077659859530870071716585793384153601734863072 : Int) * 3) * (58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375 : Int) = (19756462742999171325872211912697788817451223733998303298067342257639270227896815658512019986672167341 : Int) * 3 * 19637714906186747906614721853027145758513049382281552206834362679046660012747058278359559181467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH2)) = N3.frac (19756462742999171325872211912697788817451223733998303298067342257639270227896815658512019986672167341) (58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19756462742999171325872211912697788817451223733998303298067342257639270227896815658512019986672167341 : Int) * 58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375 = (19756462742999171325872211912697788817451223733998303298067342257639270227896815658512019986672167341 : Int) * 58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH2)) = q11EdgeS002G006082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 1 4 q11EdgeS002G006082P07LogH2 q11EdgeS002G006082P07LogH1 q11EdgeS002G006082P07LogH2_exact hBridge32
theorem q11EdgeS002G006082P07LogH0_exact : hsum (q11EdgeS002G006082P07LogY ^ 2) 0 6 = q11EdgeS002G006082P07LogH0 := by
  have hBridge1 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt2 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge6 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge8 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P07LogH0 = N3.frac (78740082093203596158113163934697253351818941483319355224680555264609635801163011907833923816629654418909181099444564712507868) (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P07LogH1 = N3.frac (19756462742999171325872211912697788817451223733998303298067342257639270227896815658512019986672167341) (58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375) := rfl
  have hInt19 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39986778247572719894769 : Int) * (19756462742999171325872211912697788817451223733998303298067342257639270227896815658512019986672167341 : Int) * (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 : Int) = (263332431553580044925197088701881980128146664338867706153931114013789171406896596888546813367741682159110379896346226179743 : Int) * 3996226141205786239402225 * 58913144718560243719844165559081437275539148146844656620503088037139980038241174835078677544402734375 := rfl
  have hBridge23 : ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH1) = N3.frac (263332431553580044925197088701881980128146664338867706153931114013789171406896596888546813367741682159110379896346226179743) (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 + (263332431553580044925197088701881980128146664338867706153931114013789171406896596888546813367741682159110379896346226179743 : Int) * 1) * (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 : Int) = (78740082093203596158113163934697253351818941483319355224680555264609635801163011907833923816629654418909181099444564712507868 : Int) * 1 * 78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH1)) = N3.frac (78740082093203596158113163934697253351818941483319355224680555264609635801163011907833923816629654418909181099444564712507868) (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78740082093203596158113163934697253351818941483319355224680555264609635801163011907833923816629654418909181099444564712507868 : Int) * 78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 = (78740082093203596158113163934697253351818941483319355224680555264609635801163011907833923816629654418909181099444564712507868 : Int) * 78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P07LogY ^ 2) * q11EdgeS002G006082P07LogH1)) = q11EdgeS002G006082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 0 5 q11EdgeS002G006082P07LogH1 q11EdgeS002G006082P07LogH0 q11EdgeS002G006082P07LogH1_exact hBridge32
theorem q11EdgeS002G006082P07LogP0_exact : (q11EdgeS002G006082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P07LogP0 := by
  have hBridge1 : q11EdgeS002G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P07LogP1_exact : (q11EdgeS002G006082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P07LogP1 := by
  have hBridge1 : q11EdgeS002G006082P07LogP1 = N3.frac (39986778247572719894769) (3996226141205786239402225) := rfl
  have hBridge2 : q11EdgeS002G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt4 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge8 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge10 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39986778247572719894769 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1 * 3996226141205786239402225 := rfl
  have hBridge15 : (q11EdgeS002G006082P07LogP0 * (q11EdgeS002G006082P07LogY ^ 2)) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39986778247572719894769 : Int) * 3996226141205786239402225 = (39986778247572719894769 : Int) * 3996226141205786239402225 := rfl
  have hBridge19 : (q11EdgeS002G006082P07LogP0 * (q11EdgeS002G006082P07LogY ^ 2)) = q11EdgeS002G006082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 0 q11EdgeS002G006082P07LogP0 q11EdgeS002G006082P07LogP1 q11EdgeS002G006082P07LogP0_exact hBridge19
theorem q11EdgeS002G006082P07LogP2_exact : (q11EdgeS002G006082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P07LogP2 := by
  have hBridge1 : q11EdgeS002G006082P07LogP2 = N3.frac (1598942434620554839868874364657750214433563361) (15969823371656488579756859493454759861125334950625) := rfl
  have hBridge2 : q11EdgeS002G006082P07LogP1 = N3.frac (39986778247572719894769) (3996226141205786239402225) := rfl
  have hBridge3 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt4 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge8 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge10 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge9.trans hBridge8
  have hInt11 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15969823371656488579756859493454759861125334950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39986778247572719894769 : Int) * (39986778247572719894769 : Int) * (15969823371656488579756859493454759861125334950625 : Int) = (1598942434620554839868874364657750214433563361 : Int) * 3996226141205786239402225 * 3996226141205786239402225 := rfl
  have hBridge15 : (q11EdgeS002G006082P07LogP1 * (q11EdgeS002G006082P07LogY ^ 2)) = N3.frac (1598942434620554839868874364657750214433563361) (15969823371656488579756859493454759861125334950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15969823371656488579756859493454759861125334950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15969823371656488579756859493454759861125334950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1598942434620554839868874364657750214433563361 : Int) * 15969823371656488579756859493454759861125334950625 = (1598942434620554839868874364657750214433563361 : Int) * 15969823371656488579756859493454759861125334950625 := rfl
  have hBridge19 : (q11EdgeS002G006082P07LogP1 * (q11EdgeS002G006082P07LogY ^ 2)) = q11EdgeS002G006082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 1 q11EdgeS002G006082P07LogP1 q11EdgeS002G006082P07LogP2 q11EdgeS002G006082P07LogP1_exact hBridge19
theorem q11EdgeS002G006082P07LogP3_exact : (q11EdgeS002G006082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P07LogP3 := by
  have hBridge1 : q11EdgeS002G006082P07LogP3 = N3.frac (63936556563806168112836846607406567246356865265841685760053613958609) (63819025628252788030263275522247076526508796165292555060370507299890140625) := rfl
  have hBridge2 : q11EdgeS002G006082P07LogP2 = N3.frac (1598942434620554839868874364657750214433563361) (15969823371656488579756859493454759861125334950625) := rfl
  have hBridge3 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt4 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge8 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge10 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge9.trans hBridge8
  have hInt11 : (15969823371656488579756859493454759861125334950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63819025628252788030263275522247076526508796165292555060370507299890140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1598942434620554839868874364657750214433563361 : Int) * (39986778247572719894769 : Int) * (63819025628252788030263275522247076526508796165292555060370507299890140625 : Int) = (63936556563806168112836846607406567246356865265841685760053613958609 : Int) * 15969823371656488579756859493454759861125334950625 * 3996226141205786239402225 := rfl
  have hBridge15 : (q11EdgeS002G006082P07LogP2 * (q11EdgeS002G006082P07LogY ^ 2)) = N3.frac (63936556563806168112836846607406567246356865265841685760053613958609) (63819025628252788030263275522247076526508796165292555060370507299890140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63819025628252788030263275522247076526508796165292555060370507299890140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63819025628252788030263275522247076526508796165292555060370507299890140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63936556563806168112836846607406567246356865265841685760053613958609 : Int) * 63819025628252788030263275522247076526508796165292555060370507299890140625 = (63936556563806168112836846607406567246356865265841685760053613958609 : Int) * 63819025628252788030263275522247076526508796165292555060370507299890140625 := rfl
  have hBridge19 : (q11EdgeS002G006082P07LogP2 * (q11EdgeS002G006082P07LogY ^ 2)) = q11EdgeS002G006082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 2 q11EdgeS002G006082P07LogP2 q11EdgeS002G006082P07LogP3 q11EdgeS002G006082P07LogP2_exact hBridge19
theorem q11EdgeS002G006082P07LogP4_exact : (q11EdgeS002G006082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P07LogP4 := by
  have hBridge1 : q11EdgeS002G006082P07LogP4 = N3.frac (2556616909230307288565924744216817714358625073860601218269595073672553391148595696001616321) (255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625) := rfl
  have hBridge2 : q11EdgeS002G006082P07LogP3 = N3.frac (63936556563806168112836846607406567246356865265841685760053613958609) (63819025628252788030263275522247076526508796165292555060370507299890140625) := rfl
  have hBridge3 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt4 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge8 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge10 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge9.trans hBridge8
  have hInt11 : (63819025628252788030263275522247076526508796165292555060370507299890140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63936556563806168112836846607406567246356865265841685760053613958609 : Int) * (39986778247572719894769 : Int) * (255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625 : Int) = (2556616909230307288565924744216817714358625073860601218269595073672553391148595696001616321 : Int) * 63819025628252788030263275522247076526508796165292555060370507299890140625 * 3996226141205786239402225 := rfl
  have hBridge15 : (q11EdgeS002G006082P07LogP3 * (q11EdgeS002G006082P07LogY ^ 2)) = N3.frac (2556616909230307288565924744216817714358625073860601218269595073672553391148595696001616321) (255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2556616909230307288565924744216817714358625073860601218269595073672553391148595696001616321 : Int) * 255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625 = (2556616909230307288565924744216817714358625073860601218269595073672553391148595696001616321 : Int) * 255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625 := rfl
  have hBridge19 : (q11EdgeS002G006082P07LogP3 * (q11EdgeS002G006082P07LogY ^ 2)) = q11EdgeS002G006082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 3 q11EdgeS002G006082P07LogP3 q11EdgeS002G006082P07LogP4 q11EdgeS002G006082P07LogP3_exact hBridge19
theorem q11EdgeS002G006082P07LogP5_exact : (q11EdgeS002G006082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P07LogP5 := by
  have hBridge1 : q11EdgeS002G006082P07LogP5 = N3.frac (102230873413387050366772499002581095768506757742965383957673311655730456032992734302017414204459141300417032924849) (1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625) := rfl
  have hBridge2 : q11EdgeS002G006082P07LogP4 = N3.frac (2556616909230307288565924744216817714358625073860601218269595073672553391148595696001616321) (255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625) := rfl
  have hBridge3 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt4 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge8 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge10 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge9.trans hBridge8
  have hInt11 : (255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2556616909230307288565924744216817714358625073860601218269595073672553391148595696001616321 : Int) * (39986778247572719894769 : Int) * (1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625 : Int) = (102230873413387050366772499002581095768506757742965383957673311655730456032992734302017414204459141300417032924849 : Int) * 255035258521905816969022361727625269591078563406253924764082632195411168996715042576098171187890625 * 3996226141205786239402225 := rfl
  have hBridge15 : (q11EdgeS002G006082P07LogP4 * (q11EdgeS002G006082P07LogY ^ 2)) = N3.frac (102230873413387050366772499002581095768506757742965383957673311655730456032992734302017414204459141300417032924849) (1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102230873413387050366772499002581095768506757742965383957673311655730456032992734302017414204459141300417032924849 : Int) * 1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625 = (102230873413387050366772499002581095768506757742965383957673311655730456032992734302017414204459141300417032924849 : Int) * 1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625 := rfl
  have hBridge19 : (q11EdgeS002G006082P07LogP4 * (q11EdgeS002G006082P07LogY ^ 2)) = q11EdgeS002G006082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 4 q11EdgeS002G006082P07LogP4 q11EdgeS002G006082P07LogP5 q11EdgeS002G006082P07LogP4_exact hBridge19
theorem q11EdgeS002G006082P07LogP6_exact : (q11EdgeS002G006082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P07LogP6 := by
  have hBridge1 : q11EdgeS002G006082P07LogP6 = N3.frac (4087883265236785599261009926036164205612471170816834933991510457898062491997013470232004646507648591879398429443769723872237727565214881) (4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625) := rfl
  have hBridge2 : q11EdgeS002G006082P07LogP5 = N3.frac (102230873413387050366772499002581095768506757742965383957673311655730456032992734302017414204459141300417032924849) (1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625) := rfl
  have hBridge3 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hInt4 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge8 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge10 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge9.trans hBridge8
  have hInt11 : (1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102230873413387050366772499002581095768506757742965383957673311655730456032992734302017414204459141300417032924849 : Int) * (39986778247572719894769 : Int) * (4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625 : Int) = (4087883265236785599261009926036164205612471170816834933991510457898062491997013470232004646507648591879398429443769723872237727565214881 : Int) * 1019178567034415793677765803194745082749231101545201136604241872085660345840988510531758142899505360217533385968158681640625 * 3996226141205786239402225 := rfl
  have hBridge15 : (q11EdgeS002G006082P07LogP5 * (q11EdgeS002G006082P07LogY ^ 2)) = N3.frac (4087883265236785599261009926036164205612471170816834933991510457898062491997013470232004646507648591879398429443769723872237727565214881) (4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4087883265236785599261009926036164205612471170816834933991510457898062491997013470232004646507648591879398429443769723872237727565214881 : Int) * 4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625 = (4087883265236785599261009926036164205612471170816834933991510457898062491997013470232004646507648591879398429443769723872237727565214881 : Int) * 4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625 := rfl
  have hBridge19 : (q11EdgeS002G006082P07LogP5 * (q11EdgeS002G006082P07LogY ^ 2)) = q11EdgeS002G006082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07LogY ^ 2) 5 q11EdgeS002G006082P07LogP5 q11EdgeS002G006082P07LogP6 q11EdgeS002G006082P07LogP5_exact hBridge19
def q11EdgeS002G006082P07LogPositive : QI := ⟨((541415495637 : Rat) / 1099511627776), ((67676936955 : Rat) / 137438953472)⟩
theorem q11EdgeS002G006082P07LogPositive_exact : logPos q11EdgeS002G006082P07LogArgument q11EdgeS002G006082P07LogK = q11EdgeS002G006082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P07LogArgument q11EdgeS002G006082P07LogK q11EdgeS002G006082P07LogDown q11EdgeS002G006082P07LogUp q11EdgeS002G006082P07LogY q11EdgeS002G006082P07LogH0 q11EdgeS002G006082P07LogP6 q11EdgeS002G006082P07LogPositive
    q11EdgeS002G006082P07LogDown_exact q11EdgeS002G006082P07LogUp_exact q11EdgeS002G006082P07LogY_exact q11EdgeS002G006082P07LogH0_exact q11EdgeS002G006082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P07LogDown = N3.frac (899544684889) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P07LogUp = N3.frac (449772342445) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G006082P07LogY = N3.frac (-199966942887) (1999056312665) := rfl
  have hBridge7 : q11EdgeS002G006082P07LogH0 = N3.frac (78740082093203596158113163934697253351818941483319355224680555264609635801163011907833923816629654418909181099444564712507868) (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125) := rfl
  have hBridge8 : q11EdgeS002G006082P07LogP6 = N3.frac (4087883265236785599261009926036164205612471170816834933991510457898062491997013470232004646507648591879398429443769723872237727565214881) (4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (899544684889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899544684888 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999056312665 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999056312664 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199966942887 : Int) * 1 < (0 : Int) * 1999056312665 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199966942886 rfl
  have hBridge16 : q11EdgeS002G006082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G006082P07LogY) = N3.frac (199966942887) (1999056312665) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199966942887) (1999056312665))
  have hInt18 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199966942887 : Int) * (78740082093203596158113163934697253351818941483319355224680555264609635801163011907833923816629654418909181099444564712507868 : Int) * (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 : Int) = (-15745413498849334923812427674212473858638947589159716569395361647417642214601034490350727151721091166016559389752571139288636414894134916 : Int) * 1999056312665 * 78476749661650016113187966845995371371690794818980487518526624150595846629756115310945377003261912736750070719548218486328125 := rfl
  have hBridge22 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0) = N3.frac (-15745413498849334923812427674212473858638947589159716569395361647417642214601034490350727151721091166016559389752571139288636414894134916) (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15745413498849334923812427674212473858638947589159716569395361647417642214601034490350727151721091166016559389752571139288636414894134916 : Int) * (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 : Int) = (-31490826997698669847624855348424947717277895178319433138790723294835284429202068980701454303442182332033118779505142278577272829788269832 : Int) * 1 * 156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) = N3.frac (-31490826997698669847624855348424947717277895178319433138790723294835284429202068980701454303442182332033118779505142278577272829788269832) (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8141892550300115831478476220865522777126837748477440147227951734969845090505358472957553926204296900011899906516141915771792669913475491122139146015885009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199966942887 : Int) * (4087883265236785599261009926036164205612471170816834933991510457898062491997013470232004646507648591879398429443769723872237727565214881 : Int) * (8141892550300115831478476220865522777126837748477440147227951734969845090505358472957553926204296900011899906516141915771792669913475491122139146015885009765625 : Int) = (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447 : Int) * 1999056312665 * 4072868032139586165947711142071266908687985600977872664638406850934824758770327230469376751575050858404478545613458278077182507599190194082275390625 := rfl
  have hBridge32 : ((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) = N3.frac (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447) (8141892550300115831478476220865522777126837748477440147227951734969845090505358472957553926204296900011899906516141915771792669913475491122139146015885009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999056312665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199966942887 : Int) * (-199966942887 : Int) * (3996226141205786239402225 : Int) = (39986778247572719894769 : Int) * 1999056312665 * 1999056312665 := rfl
  have hBridge37 : (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) = N3.frac (39986778247572719894769) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G006082P07LogY ^ 2) = (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogY) := pow_two q11EdgeS002G006082P07LogY
  have hBridge39 : (q11EdgeS002G006082P07LogY ^ 2) = N3.frac (39986778247572719894769) (3996226141205786239402225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3996226141205786239402225 - (39986778247572719894769 : Int) * 1) * (3996226141205786239402225 : Int) = (3956239362958213519507456 : Int) * 1 * 3996226141205786239402225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2)) = N3.frac (3956239362958213519507456) (3996226141205786239402225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8141892550300115831478476220865522777126837748477440147227951734969845090505358472957553926204296900011899906516141915771792669913475491122139146015885009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3996226141205786239402225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8060423674310485024627162975129415501810629545210580368808921458550583081012227041570146053304828199183096404573275516906619200388847918090029524582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3956239362958213519507456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447 : Int) * 3996226141205786239402225 * (8060423674310485024627162975129415501810629545210580368808921458550583081012227041570146053304828199183096404573275516906619200388847918090029524582400000000000 : Int) = (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447 : Int) * 8141892550300115831478476220865522777126837748477440147227951734969845090505358472957553926204296900011899906516141915771792669913475491122139146015885009765625 * (3956239362958213519507456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))) = N3.frac (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447) (8060423674310485024627162975129415501810629545210580368808921458550583081012227041570146053304828199183096404573275516906619200388847918090029524582400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8060423674310485024627162975129415501810629545210580368808921458550583081012227041570146053304828199183096404573275516906619200388847918090029524582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447 : Int) * (4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000 : Int) = (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447 : Int) * 1 * 8060423674310485024627162975129415501810629545210580368808921458550583081012227041570146053304828199183096404573275516906619200388847918090029524582400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2)))) = N3.frac (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447) (4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G006082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G006082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G006082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G006082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((449772342445 : Int) * 1099511627776 - (899544684889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G006082P07LogUp - q11EdgeS002G006082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899544684889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (899544684889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (899544684889 : Int) = (1 : Int) * 1099511627776 * (899544684889 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G006082P07LogUp - q11EdgeS002G006082P07LogDown) / q11EdgeS002G006082P07LogDown) = N3.frac (1) (899544684889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (62065262292190734689629154908496499363941847498121468839828695230839489723794148220090124610447177133709842315214221480180967842994128969293227339284480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31490826997698669847624855348424947717277895178319433138790723294835284429202068980701454303442182332033118779505142278577272829788269832 : Int) * 4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000 - (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447 : Int) * 156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125) * (62065262292190734689629154908496499363941847498121468839828695230839489723794148220090124610447177133709842315214221480180967842994128969293227339284480000000000 : Int) = (-12458524934052858322987321379653365463132139976849959016487096495315989656620081947424825590913127632031955043638135611186738688167618471341929148416552372709023 : Int) * 156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 * 4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) = N3.frac (-12458524934052858322987321379653365463132139976849959016487096495315989656620081947424825590913127632031955043638135611186738688167618471341929148416552372709023) (62065262292190734689629154908496499363941847498121468839828695230839489723794148220090124610447177133709842315214221480180967842994128969293227339284480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G006082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (62065262292190734689629154908496499363941847498121468839828695230839489723794148220090124610447177133709842315214221480180967842994128969293227339284480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12458524934052858322987321379653365463132139976849959016487096495315989656620081947424825590913127632031955043638135611186738688167618471341929148416552372709023 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 62065262292190734689629154908496499363941847498121468839828695230839489723794148220090124610447177133709842315214221480180967842994128969293227339284480000000000) * (3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 : Int) = (1492277179418585837280532528785111997904211033157556342647865648573645236444073296185789542040002752821408021790363180663429294689118386341789677555307013249782655907517 : Int) * 62065262292190734689629154908496499363941847498121468839828695230839489723794148220090124610447177133709842315214221480180967842994128969293227339284480000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) + ((q11EdgeS002G006082P07LogK : Rat) * L2.lo)) = N3.frac (1492277179418585837280532528785111997904211033157556342647865648573645236444073296185789542040002752821408021790363180663429294689118386341789677555307013249782655907517) (3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31490826997698669847624855348424947717277895178319433138790723294835284429202068980701454303442182332033118779505142278577272829788269832 : Int) * 4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000 + (817441519428327378458890441285613742000262747469664052383586786677365080405123687176452947787713589981013637732499799551539522152919989676809501447 : Int) * 156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125) * (310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000 : Int) = (-62292624670138405620944644481984158187702715367981754619325154212512875917952095514741738906740464406200467325333601955722888471707155270298096063672533200322277 : Int) * 156879441808552367570967372281203777015949503457354219533369889148120470826344127341733015267369046952762595208298044981948889277783203125 * 4030211837155242512313581487564707750905314772605290184404460729275291540506113520785073026652414099591548202286637758453309600194423959045014762291200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) = N3.frac (-62292624670138405620944644481984158187702715367981754619325154212512875917952095514741738906740464406200467325333601955722888471707155270298096063672533200322277) (310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899544684889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62292624670138405620944644481984158187702715367981754619325154212512875917952095514741738906740464406200467325333601955722888471707155270298096063672533200322277 : Int) * 899544684889 + (1 : Int) * 310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000) * (310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000 : Int) = (-62292624669793424080089621115931972166310931873430622670403925257078160754016186281043296604187170215333616123989702408447764549265833086724794858270933200322277 : Int) * 310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000 * 899544684889 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) + ((q11EdgeS002G006082P07LogUp - q11EdgeS002G006082P07LogDown) / q11EdgeS002G006082P07LogDown)) = N3.frac (-62292624669793424080089621115931972166310931873430622670403925257078160754016186281043296604187170215333616123989702408447764549265833086724794858270933200322277) (310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G006082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62292624669793424080089621115931972166310931873430622670403925257078160754016186281043296604187170215333616123989702408447764549265833086724794858270933200322277 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000) * (3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 : Int) = (1492277179423184153053553154701086693439346909967728753867116297567711592628481176383397245155212114988660069810414074541890994915176300183447448287990600242646954117443 : Int) * 310326311460953673448145774542482496819709237490607344199143476154197448618970741100450623052235885668549211576071107400904839214970644846466136696422400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) + ((q11EdgeS002G006082P07LogUp - q11EdgeS002G006082P07LogDown) / q11EdgeS002G006082P07LogDown)) + ((q11EdgeS002G006082P07LogK : Rat) * L2.hi)) = N3.frac (1492277179423184153053553154701086693439346909967728753867116297567711592628481176383397245155212114988660069810414074541890994915176300183447448287990600242646954117443) (3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541415495637 : Int) * 3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 ≤ (1492277179418585837280532528785111997904211033157556342647865648573645236444073296185789542040002752821408021790363180663429294689118386341789677555307013249782655907517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360183643801200113590971576609454000242493225559824968762038313906535751098254106600954014186954329063285489976095129897343470377677079934947531585327675086519184392192 rfl
  have hInt115 : (1492277179418585837280532528785111997904211033157556342647865648573645236444073296185789542040002752821408021790363180663429294689118386341789677555307013249782655907517 : Int) * 1099511627776 < ((541415495637 : Int)+1) * 3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670346741559675603676077002906976632762479796809387376932722195411798708071382036958134101557536741918640404321474278314617850081020623643823334590672324913480815607807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) + ((q11EdgeS002G006082P07LogK : Rat) * L2.lo))) = N3.frac (541415495637) 1099511627776 := root129_rdn_cert (541415495637 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541415495640 : Int)-1) * 3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 < (1492277179423184153053553154701086693439346909967728753867116297567711592628481176383397245155212114988660069810414074541890994915176300183447448287990600242646954117443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355024533701412824352582907039840047122225595706526179782833548945179619552224012763169642247982666495309916052214235898904849148178689389748698516053096558138404896767 rfl
  have hInt119 : (1492277179423184153053553154701086693439346909967728753867116297567711592628481176383397245155212114988660069810414074541890994915176300183447448287990600242646954117443 : Int) * 1099511627776 ≤ (541415495640 : Int) * 3030530385360875717267048579516430633004973022369212345694760509318334459169636143559088115744491070981925894297569408211961320458697703578770866176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1675505851659462892914465672476590585882747426662686165911926960373154839617412130795918473496508404486615978245355172313056471310519014189022167659946903441861595103232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) + ((q11EdgeS002G006082P07LogUp - q11EdgeS002G006082P07LogDown) / q11EdgeS002G006082P07LogDown)) + ((q11EdgeS002G006082P07LogK : Rat) * L2.hi))) = N3.frac (541415495640) 1099511627776 := root129_rup_cert (541415495640 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G006082P07LogPositive.lo = N3.frac (541415495637) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G006082P07LogPositive.hi = N3.frac (67676936955) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541415495637 : Int) * 1099511627776 = (541415495637 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) + ((q11EdgeS002G006082P07LogK : Rat) * L2.lo))) = q11EdgeS002G006082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541415495640 : Int) * 137438953472 = (67676936955 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G006082P07LogY * q11EdgeS002G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G006082P07LogY) * q11EdgeS002G006082P07LogP6) / ((1 : Rat) - (q11EdgeS002G006082P07LogY ^ 2))))) + ((q11EdgeS002G006082P07LogUp - q11EdgeS002G006082P07LogDown) / q11EdgeS002G006082P07LogDown)) + ((q11EdgeS002G006082P07LogK : Rat) * L2.hi))) = q11EdgeS002G006082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G006082P07LogValue : QI := ⟨((541415495637 : Rat) / 1099511627776), ((67676936955 : Rat) / 137438953472)⟩
theorem q11EdgeS002G006082P07LogValue_exact : logI q11EdgeS002G006082P07LogArgument = q11EdgeS002G006082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P07LogArgument q11EdgeS002G006082P07LogK q11EdgeS002G006082P07LogPositive q11EdgeS002G006082P07LogValue q11EdgeS002G006082P07LogK_exact q11EdgeS002G006082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P07LogArgument = N3.frac (40301291632962513506335183901888618077849) (24630093151102776149149707626304281640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24630093151102776149149707626304281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24630093151102776149149707626304281640624 rfl
  have hInt7 : (0 : Int) * 24630093151102776149149707626304281640625 < (40301291632962513506335183901888618077849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40301291632962513506335183901888618077848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P07LogPositive.lo = N3.frac (541415495637) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082P07LogPositive.hi = N3.frac (67676936955) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G006082P07LogValue.lo = N3.frac (541415495637) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082P07LogValue.hi = N3.frac (67676936955) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541415495637 : Int) * 1099511627776 = (541415495637 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082P07LogPositive.lo = q11EdgeS002G006082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67676936955 : Int) * 137438953472 = (67676936955 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G006082P07LogPositive.hi = q11EdgeS002G006082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P07AtanMagnitude : Rat := ((199339148212877466043 : Rat) / 23773843246875000000)
def q11EdgeS002G006082P07AtanReduced : Rat := ((23773843246875000000 : Rat) / 199339148212877466043)
def q11EdgeS002G006082P07AtanRatio : Rat := ((23773843246875000000 : Rat) / 199339148212877466043)
def q11EdgeS002G006082P07AtanDown : Rat := ((32782844365 : Rat) / 274877906944)
def q11EdgeS002G006082P07AtanUp : Rat := ((131131377461 : Rat) / 1099511627776)
def q11EdgeS002G006082P07AtanIndex : Nat := 0
theorem q11EdgeS002G006082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P07AtanArgument = q11EdgeS002G006082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P07AtanArgument = N3.frac (199339148212877466043) (23773843246875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23773843246875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23773843246874999999 rfl
  have hInt5 : (0 : Int) * 23773843246875000000 ≤ (199339148212877466043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199339148212877466043 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P07AtanMagnitude = N3.frac (199339148212877466043) (23773843246875000000) := rfl
  have hInt8 : (23773843246875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23773843246875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199339148212877466043 : Int) * 23773843246875000000 = (199339148212877466043 : Int) * 23773843246875000000 := rfl
  have hBridge11 : q11EdgeS002G006082P07AtanArgument = q11EdgeS002G006082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P07AtanMagnitude = q11EdgeS002G006082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P07AtanMagnitude = N3.frac (199339148212877466043) (23773843246875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23773843246875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23773843246874999999 rfl
  have hInt5 : (1 : Int) * 23773843246875000000 < (199339148212877466043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175565304966002466042 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23773843246875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23773843246875000000 * (199339148212877466043 : Int) = (23773843246875000000 : Int) * 1 * (199339148212877466043 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P07AtanMagnitude) = N3.frac (23773843246875000000) (199339148212877466043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P07AtanReduced = N3.frac (23773843246875000000) (199339148212877466043) := rfl
  have hInt14 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23773843246875000000 : Int) * 199339148212877466043 = (23773843246875000000 : Int) * 199339148212877466043 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P07AtanMagnitude) = q11EdgeS002G006082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P07AtanIndex_exact : atIdx q11EdgeS002G006082P07AtanReduced = q11EdgeS002G006082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P07AtanReduced = N3.frac (23773843246875000000) (199339148212877466043) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (199339148212877466043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199339148212877466042 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23773843246875000000 : Int) * 8 < (1 : Int) * 199339148212877466043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9148402237877466042 rfl
  have hBridge13 : q11EdgeS002G006082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082P07AtanIndex]
theorem q11EdgeS002G006082P07AtanRatio_exact : (q11EdgeS002G006082P07AtanReduced - (q11EdgeS002G006082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P07AtanReduced * ((q11EdgeS002G006082P07AtanIndex : Rat) / 4)) = q11EdgeS002G006082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P07AtanReduced = N3.frac (23773843246875000000) (199339148212877466043) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23773843246875000000 : Int) * 1 - (0 : Int) * 199339148212877466043) * (199339148212877466043 : Int) = (23773843246875000000 : Int) * 199339148212877466043 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082P07AtanReduced - ((q11EdgeS002G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (23773843246875000000) (199339148212877466043) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23773843246875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 199339148212877466043 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082P07AtanReduced * ((q11EdgeS002G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P07AtanReduced * ((q11EdgeS002G006082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23773843246875000000 : Int) * 1 * (199339148212877466043 : Int) = (23773843246875000000 : Int) * 199339148212877466043 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P07AtanReduced - ((q11EdgeS002G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P07AtanReduced * ((q11EdgeS002G006082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23773843246875000000) (199339148212877466043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P07AtanRatio = N3.frac (23773843246875000000) (199339148212877466043) := rfl
  have hInt35 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (199339148212877466043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23773843246875000000 : Int) * 199339148212877466043 = (23773843246875000000 : Int) * 199339148212877466043 := rfl
  have hBridge38 : ((q11EdgeS002G006082P07AtanReduced - ((q11EdgeS002G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P07AtanReduced * ((q11EdgeS002G006082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P07AtanDown_exact : rdn q11EdgeS002G006082P07AtanRatio = q11EdgeS002G006082P07AtanDown := by
  have hBridge1 : q11EdgeS002G006082P07AtanRatio = N3.frac (23773843246875000000) (199339148212877466043) := rfl
  have hInt2 : 0 < (199339148212877466043 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131131377460 : Int) * 199339148212877466043 ≤ (23773843246875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5276842787034409220 rfl
  have hInt4 : (23773843246875000000 : Int) * 1099511627776 < ((131131377460 : Int)+1) * 199339148212877466043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194062305425843056822 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P07AtanRatio) = N3.frac (131131377460) 1099511627776 := root129_rdn_cert (131131377460 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131131377460 : Int) * 274877906944 = (32782844365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P07AtanRatio) = q11EdgeS002G006082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P07AtanUp_exact : rup q11EdgeS002G006082P07AtanRatio = q11EdgeS002G006082P07AtanUp := by
  have hBridge1 : q11EdgeS002G006082P07AtanRatio = N3.frac (23773843246875000000) (199339148212877466043) := rfl
  have hInt2 : 0 < (199339148212877466043 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131131377461 : Int)-1) * 199339148212877466043 < (23773843246875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5276842787034409219 rfl
  have hInt4 : (23773843246875000000 : Int) * 1099511627776 ≤ (131131377461 : Int) * 199339148212877466043 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194062305425843056823 rfl
  have hBridge5 : (rup q11EdgeS002G006082P07AtanRatio) = N3.frac (131131377461) 1099511627776 := root129_rup_cert (131131377461 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P07AtanUp = N3.frac (131131377461) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131131377461 : Int) * 1099511627776 = (131131377461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P07AtanRatio) = q11EdgeS002G006082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P07AtanH0 : Rat := ((1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS002G006082P07AtanH1 : Rat := ((7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911 : Rat) / (693 * 2 ^ 304))
def q11EdgeS002G006082P07AtanH2 : Rat := ((295928005685579870907563186345661934075135104350901512184884527638183133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G006082P07AtanH3 : Rat := ((559010208691259589709541902643552018364821455279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G006082P07AtanH4 : Rat := ((821464067023119247331471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G006082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P07AtanP1 : Rat := ((1074714884659812253225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G006082P07AtanP2 : Rat := ((1155012083309353554808321211305851522900625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G006082P07AtanP3 : Rat := ((1241308677894501366961258556559549659366643778354859069010765625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G006082P07AtanP4 : Rat := ((1334052912590613076540927117879454430743829646361950532990500019374381538813625390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G006082P07AtanP5 : Rat := ((1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G006082P07AtanP6 : Rat := ((1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G006082P07AtanH6_exact : hsum (-q11EdgeS002G006082P07AtanDown ^ 2) 6 0 = q11EdgeS002G006082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge8 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (-1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P07AtanH5_exact : hsum (-q11EdgeS002G006082P07AtanDown ^ 2) 5 1 = q11EdgeS002G006082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge8 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (-1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1074714884659812253225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH6)) = q11EdgeS002G006082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P07AtanDown ^ 2) 5 0 q11EdgeS002G006082P07AtanH6 q11EdgeS002G006082P07AtanH5 q11EdgeS002G006082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3a953a7215a99ae : q11EdgeS002G006082P07AtanH4 = N3.frac (821464067023119247331471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanH4_exact : hsum (-q11EdgeS002G006082P07AtanDown ^ 2) 4 2 = q11EdgeS002G006082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge8 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (-1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P07AtanH4 = N3.frac (821464067023119247331471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e3a953a7215a99ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1074714884659812253225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1074714884659812253225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH5) = N3.frac (-1074714884659812253225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1074714884659812253225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821464067023119247331471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH5)) = N3.frac (821464067023119247331471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821464067023119247331471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821464067023119247331471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH5)) = q11EdgeS002G006082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P07AtanDown ^ 2) 4 1 q11EdgeS002G006082P07AtanH5 q11EdgeS002G006082P07AtanH4 q11EdgeS002G006082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ea538d349b3dcfc : q11EdgeS002G006082P07AtanH3 = N3.frac (559010208691259589709541902643552018364821455279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanH3_exact : hsum (-q11EdgeS002G006082P07AtanDown ^ 2) 3 3 = q11EdgeS002G006082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge8 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (-1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P07AtanH3 = N3.frac (559010208691259589709541902643552018364821455279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5ea538d349b3dcfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P07AtanH4 = N3.frac (821464067023119247331471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e3a953a7215a99ae
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1074714884659812253225 : Int) * (821464067023119247331471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-882839660042931884219905894064007948963743975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH4) = N3.frac (-882839660042931884219905894064007948963743975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-882839660042931884219905894064007948963743975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559010208691259589709541902643552018364821455279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH4)) = N3.frac (559010208691259589709541902643552018364821455279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559010208691259589709541902643552018364821455279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559010208691259589709541902643552018364821455279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH4)) = q11EdgeS002G006082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P07AtanDown ^ 2) 3 2 q11EdgeS002G006082P07AtanH4 q11EdgeS002G006082P07AtanH3 q11EdgeS002G006082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c72089a7843a7513 : q11EdgeS002G006082P07AtanH2 = N3.frac (295928005685579870907563186345661934075135104350901512184884527638183133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanH2_exact : hsum (-q11EdgeS002G006082P07AtanDown ^ 2) 2 4 = q11EdgeS002G006082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge8 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (-1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P07AtanH2 = N3.frac (295928005685579870907563186345661934075135104350901512184884527638183133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c72089a7843a7513
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P07AtanH3 = N3.frac (559010208691259589709541902643552018364821455279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5ea538d349b3dcfc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1074714884659812253225 : Int) * (559010208691259589709541902643552018364821455279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-600776591957284627140935387842346166830710601245671097118460561024775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH3) = N3.frac (-600776591957284627140935387842346166830710601245671097118460561024775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-600776591957284627140935387842346166830710601245671097118460561024775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (295928005685579870907563186345661934075135104350901512184884527638183133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH3)) = N3.frac (295928005685579870907563186345661934075135104350901512184884527638183133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (295928005685579870907563186345661934075135104350901512184884527638183133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (295928005685579870907563186345661934075135104350901512184884527638183133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH3)) = q11EdgeS002G006082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P07AtanDown ^ 2) 2 3 q11EdgeS002G006082P07AtanH3 q11EdgeS002G006082P07AtanH2 q11EdgeS002G006082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5ade971ff9bcf427 : q11EdgeS002G006082P07AtanH1 = N3.frac (7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanH1_exact : hsum (-q11EdgeS002G006082P07AtanDown ^ 2) 1 5 = q11EdgeS002G006082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge8 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (-1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P07AtanH1 = N3.frac (7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5ade971ff9bcf427
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P07AtanH2 = N3.frac (295928005685579870907563186345661934075135104350901512184884527638183133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c72089a7843a7513
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1074714884659812253225 : Int) * (295928005685579870907563186345661934075135104350901512184884527638183133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-63607646499597247131787962010074468211913245076606662722253317897766646544048194505983970785 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH2) = N3.frac (-63607646499597247131787962010074468211913245076606662722253317897766646544048194505983970785) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-63607646499597247131787962010074468211913245076606662722253317897766646544048194505983970785 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH2)) = N3.frac (7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH2)) = q11EdgeS002G006082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P07AtanDown ^ 2) 1 4 q11EdgeS002G006082P07AtanH2 q11EdgeS002G006082P07AtanH1 q11EdgeS002G006082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_81d0ec5151243184 : q11EdgeS002G006082P07AtanH0 = N3.frac (1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanH0_exact : hsum (-q11EdgeS002G006082P07AtanDown ^ 2) 0 6 = q11EdgeS002G006082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge8 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (-1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P07AtanH0 = N3.frac (1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81d0ec5151243184
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P07AtanH1 = N3.frac (7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5ade971ff9bcf427
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1074714884659812253225 : Int) * (7465277322032663327716387302350987215034313937912693719628921782916026637381244271547852730911 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-8023044656101845863257636691853590251812069973958382108084722393449336041797201847646853844314211048116856516937975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH1) = N3.frac (-8023044656101845863257636691853590251812069973958382108084722393449336041797201847646853844314211048116856516937975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-8023044656101845863257636691853590251812069973958382108084722393449336041797201847646853844314211048116856516937975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH1)) = N3.frac (1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P07AtanDown ^ 2)) * q11EdgeS002G006082P07AtanH1)) = q11EdgeS002G006082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P07AtanDown ^ 2) 0 5 q11EdgeS002G006082P07AtanH1 q11EdgeS002G006082P07AtanH0 q11EdgeS002G006082P07AtanH1_exact hBridge33
theorem q11EdgeS002G006082P07AtanP0_exact : (q11EdgeS002G006082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c3df98a5ff33cb6a : q11EdgeS002G006082P07AtanP1 = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanP1_exact : (q11EdgeS002G006082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P07AtanP1 = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c3df98a5ff33cb6a
  have hBridge2 : q11EdgeS002G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge10 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1074714884659812253225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P07AtanP0 * (q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1074714884659812253225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1074714884659812253225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P07AtanP0 * (q11EdgeS002G006082P07AtanDown ^ 2)) = q11EdgeS002G006082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07AtanDown ^ 2) 0 q11EdgeS002G006082P07AtanP0 q11EdgeS002G006082P07AtanP1 q11EdgeS002G006082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_214c691ff5b4a85c : q11EdgeS002G006082P07AtanP2 = N3.frac (1155012083309353554808321211305851522900625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanP2_exact : (q11EdgeS002G006082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P07AtanP2 = N3.frac (1155012083309353554808321211305851522900625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_214c691ff5b4a85c
  have hBridge2 : q11EdgeS002G006082P07AtanP1 = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c3df98a5ff33cb6a
  have hBridge3 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge10 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1074714884659812253225 : Int) * (1074714884659812253225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1155012083309353554808321211305851522900625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P07AtanP1 * (q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (1155012083309353554808321211305851522900625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1155012083309353554808321211305851522900625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1155012083309353554808321211305851522900625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P07AtanP1 * (q11EdgeS002G006082P07AtanDown ^ 2)) = q11EdgeS002G006082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07AtanDown ^ 2) 1 q11EdgeS002G006082P07AtanP1 q11EdgeS002G006082P07AtanP2 q11EdgeS002G006082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_55fdbfa7fd68bb3b : q11EdgeS002G006082P07AtanP3 = N3.frac (1241308677894501366961258556559549659366643778354859069010765625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanP3_exact : (q11EdgeS002G006082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P07AtanP3 = N3.frac (1241308677894501366961258556559549659366643778354859069010765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_55fdbfa7fd68bb3b
  have hBridge2 : q11EdgeS002G006082P07AtanP2 = N3.frac (1155012083309353554808321211305851522900625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_214c691ff5b4a85c
  have hBridge3 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge10 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1155012083309353554808321211305851522900625 : Int) * (1074714884659812253225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1241308677894501366961258556559549659366643778354859069010765625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P07AtanP2 * (q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (1241308677894501366961258556559549659366643778354859069010765625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1241308677894501366961258556559549659366643778354859069010765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1241308677894501366961258556559549659366643778354859069010765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P07AtanP2 * (q11EdgeS002G006082P07AtanDown ^ 2)) = q11EdgeS002G006082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07AtanDown ^ 2) 2 q11EdgeS002G006082P07AtanP2 q11EdgeS002G006082P07AtanP3 q11EdgeS002G006082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_64ad245d48eaa56e : q11EdgeS002G006082P07AtanP4 = N3.frac (1334052912590613076540927117879454430743829646361950532990500019374381538813625390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanP4_exact : (q11EdgeS002G006082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P07AtanP4 = N3.frac (1334052912590613076540927117879454430743829646361950532990500019374381538813625390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_64ad245d48eaa56e
  have hBridge2 : q11EdgeS002G006082P07AtanP3 = N3.frac (1241308677894501366961258556559549659366643778354859069010765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_55fdbfa7fd68bb3b
  have hBridge3 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge10 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1241308677894501366961258556559549659366643778354859069010765625 : Int) * (1074714884659812253225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1334052912590613076540927117879454430743829646361950532990500019374381538813625390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P07AtanP3 * (q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (1334052912590613076540927117879454430743829646361950532990500019374381538813625390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1334052912590613076540927117879454430743829646361950532990500019374381538813625390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1334052912590613076540927117879454430743829646361950532990500019374381538813625390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P07AtanP3 * (q11EdgeS002G006082P07AtanDown ^ 2)) = q11EdgeS002G006082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07AtanDown ^ 2) 3 q11EdgeS002G006082P07AtanP3 q11EdgeS002G006082P07AtanP4 q11EdgeS002G006082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab5093c638c34bd8 : q11EdgeS002G006082P07AtanP5 = N3.frac (1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanP5_exact : (q11EdgeS002G006082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P07AtanP5 = N3.frac (1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ab5093c638c34bd8
  have hBridge2 : q11EdgeS002G006082P07AtanP4 = N3.frac (1334052912590613076540927117879454430743829646361950532990500019374381538813625390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_64ad245d48eaa56e
  have hBridge3 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge10 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1334052912590613076540927117879454430743829646361950532990500019374381538813625390625 : Int) * (1074714884659812253225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P07AtanP4 * (q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P07AtanP4 * (q11EdgeS002G006082P07AtanDown ^ 2)) = q11EdgeS002G006082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07AtanDown ^ 2) 4 q11EdgeS002G006082P07AtanP4 q11EdgeS002G006082P07AtanP5 q11EdgeS002G006082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_02a6c16eee8744f8 : q11EdgeS002G006082P07AtanP6 = N3.frac (1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanP6_exact : (q11EdgeS002G006082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P07AtanP6 = N3.frac (1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_02a6c16eee8744f8
  have hBridge2 : q11EdgeS002G006082P07AtanP5 = N3.frac (1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ab5093c638c34bd8
  have hBridge3 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32782844365 : Int) * (32782844365 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1074714884659812253225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P07AtanDown ^ 2) = (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanDown) := pow_two q11EdgeS002G006082P07AtanDown
  have hBridge10 : (q11EdgeS002G006082P07AtanDown ^ 2) = N3.frac (1074714884659812253225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1433726522084907330221351994760890705098688923988440640808256906502387723360643747270462524819352041015625 : Int) * (1074714884659812253225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P07AtanP5 * (q11EdgeS002G006082P07AtanDown ^ 2)) = N3.frac (1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P07AtanP5 * (q11EdgeS002G006082P07AtanDown ^ 2)) = q11EdgeS002G006082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P07AtanDown ^ 2) 5 q11EdgeS002G006082P07AtanP5 q11EdgeS002G006082P07AtanP6 q11EdgeS002G006082P07AtanP5_exact hBridge19
def q11EdgeS002G006082P07AtanSeries : QI := ⟨((54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Rat) / (9009 * 2 ^ 494)), ((54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G006082P07AtanShifted : QI := ⟨((54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Rat) / (9009 * 2 ^ 494)), ((54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G006082P07AtanPositive : QI := ⟨((63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063 : Rat) / (859165191650390625 * 2 ^ 494)), ((63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G006082P07AtanValue : QI := ⟨((1596593921981 : Rat) / 1099511627776), ((1596593921983 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4bb5b36e5a4c52cf : q11EdgeS002G006082P07AtanSeries.lo = N3.frac (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66e318b713df0fd0 : q11EdgeS002G006082P07AtanSeries.hi = N3.frac (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanSeries_exact : atser q11EdgeS002G006082P07AtanRatio = q11EdgeS002G006082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P07AtanRatio q11EdgeS002G006082P07AtanDown q11EdgeS002G006082P07AtanUp q11EdgeS002G006082P07AtanH0 q11EdgeS002G006082P07AtanP6 q11EdgeS002G006082P07AtanSeries
    q11EdgeS002G006082P07AtanDown_exact q11EdgeS002G006082P07AtanUp_exact q11EdgeS002G006082P07AtanH0_exact q11EdgeS002G006082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P07AtanDown = N3.frac (32782844365) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G006082P07AtanUp = N3.frac (131131377461) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G006082P07AtanH0 = N3.frac (1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_81d0ec5151243184
  have hBridge7 : q11EdgeS002G006082P07AtanP6 = N3.frac (1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_02a6c16eee8744f8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (32782844365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32782844365 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (32782844365 : Int) * (1698576348725234035018578287645616682680704137178076276697425735677943488186175732759233553320388697644320218313225993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (55684164082329313518215011887454453982769114717720484869070384088875649136472615191585785595188231656178791843185310549591579445 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanH0) = N3.frac (55684164082329313518215011887454453982769114717720484869070384088875649136472615191585785595188231656178791843185310549591579445) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32782844365 : Int) * (1540847233816194946594875433691288659535847366735446735557295260579771342498566932606264769160608371704249820329522148681640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (50513355056437083950719288049263393581853157362083228460522122067938763588417629987166621751374875938296491668941937615050614542236328125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanP6) = N3.frac (50513355056437083950719288049263393581853157362083228460522122067938763588417629987166621751374875938296491668941937615050614542236328125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (50513355056437083950719288049263393581853157362083228460522122067938763588417629987166621751374875938296491668941937615050614542236328125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (50513355056437083950719288049263393581853157362083228460522122067938763588417629987166621751374875938296491668941937615050614542236328125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanP6) / (13 : Rat)) = N3.frac (50513355056437083950719288049263393581853157362083228460522122067938763588417629987166621751374875938296491668941937615050614542236328125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((55684164082329313518215011887454453982769114717720484869070384088875649136472615191585785595188231656178791843185310549591579445 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (50513355056437083950719288049263393581853157362083228460522122067938763588417629987166621751374875938296491668941937615050614542236328125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanH0) - ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanP6) / (13 : Rat))) = N3.frac (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((55684164082329313518215011887454453982769114717720484869070384088875649136472615191585785595188231656178791843185310549591579445 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (50513355056437083950719288049263393581853157362083228460522122067938763588417629987166621751374875938296491668941937615050614542236328125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (54695894258548192481862593116474073907983742150954601924341360978566581876973443002154504284266242275872688067064255230490247815112287874687360479764385 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanH0) + ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanP6) / (13 : Rat))) = N3.frac (54695894258548192481862593116474073907983742150954601924341360978566581876973443002154504284266242275872688067064255230490247815112287874687360479764385) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((131131377461 : Int) * 274877906944 - (32782844365 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G006082P07AtanUp - q11EdgeS002G006082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((54695894258548192481862593116474073907983742150954601924341360978566581876973443002154504284266242275872688067064255230490247815112287874687360479764385 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanH0) + ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P07AtanUp - q11EdgeS002G006082P07AtanDown)) = N3.frac (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082P07AtanSeries.lo = N3.frac (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4bb5b36e5a4c52cf
  have hBridge52 : q11EdgeS002G006082P07AtanSeries.hi = N3.frac (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66e318b713df0fd0
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanH0) - ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanP6) / (13 : Rat))) = q11EdgeS002G006082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanH0) + ((q11EdgeS002G006082P07AtanDown * q11EdgeS002G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P07AtanUp - q11EdgeS002G006082P07AtanDown)) = q11EdgeS002G006082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0d670fbc9bef017a : q11EdgeS002G006082P07AtanShifted.lo = N3.frac (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1ab1e74ce0b127d : q11EdgeS002G006082P07AtanShifted.hi = N3.frac (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanShifted_exact : atanS q11EdgeS002G006082P07AtanReduced = q11EdgeS002G006082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P07AtanReduced q11EdgeS002G006082P07AtanRatio q11EdgeS002G006082P07AtanIndex q11EdgeS002G006082P07AtanSeries q11EdgeS002G006082P07AtanShifted
    q11EdgeS002G006082P07AtanIndex_exact q11EdgeS002G006082P07AtanRatio_exact q11EdgeS002G006082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P07AtanSeries.lo = N3.frac (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4bb5b36e5a4c52cf
  have hBridge5 : q11EdgeS002G006082P07AtanSeries.hi = N3.frac (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66e318b713df0fd0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082P07AtanSeries.lo) = N3.frac (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082P07AtanSeries.hi) = N3.frac (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082P07AtanShifted.lo = N3.frac (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d670fbc9bef017a
  have hBridge17 : q11EdgeS002G006082P07AtanShifted.hi = N3.frac (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1ab1e74ce0b127d
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082P07AtanSeries.lo) = q11EdgeS002G006082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082P07AtanSeries.hi) = q11EdgeS002G006082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7cb9faed816bc343 : q11EdgeS002G006082P07AtanPositive.lo = N3.frac (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bf66ae6c357ffde : q11EdgeS002G006082P07AtanPositive.hi = N3.frac (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P07AtanPositive_exact : atanP q11EdgeS002G006082P07AtanMagnitude = q11EdgeS002G006082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P07AtanMagnitude q11EdgeS002G006082P07AtanReduced q11EdgeS002G006082P07AtanShifted q11EdgeS002G006082P07AtanPositive
    q11EdgeS002G006082P07AtanReduced_exact q11EdgeS002G006082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P07AtanMagnitude = N3.frac (199339148212877466043) (23773843246875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23773843246875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23773843246874999999 rfl
  have hInt7 : (1 : Int) * 23773843246875000000 < (199339148212877466043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175565304966002466042 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P07AtanShifted.lo = N3.frac (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d670fbc9bef017a
  have hBridge24 : q11EdgeS002G006082P07AtanShifted.hi = N3.frac (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1ab1e74ce0b127d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (54695894258967270246162056954999440831840576253354087045521012076491442370056219280337774805305964207129027008641017442147902342920493521155980603662241 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P07AtanShifted.hi) = N3.frac (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (54695894258478180971754371318118376974747463087450153448237513623920298215787279875820957449104029338125282489013776293037094289577827722931820928983135 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P07AtanShifted.lo) = N3.frac (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P07AtanPositive.lo = N3.frac (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7cb9faed816bc343
  have hBridge46 : q11EdgeS002G006082P07AtanPositive.hi = N3.frac (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bf66ae6c357ffde
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P07AtanShifted.hi) = q11EdgeS002G006082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P07AtanShifted.lo) = q11EdgeS002G006082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P07AtanValue_exact : atanI q11EdgeS002G006082P07AtanArgument = q11EdgeS002G006082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P07AtanArgument q11EdgeS002G006082P07AtanMagnitude q11EdgeS002G006082P07AtanPositive q11EdgeS002G006082P07AtanValue
    q11EdgeS002G006082P07AtanMagnitude_exact q11EdgeS002G006082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P07AtanArgument = N3.frac (199339148212877466043) (23773843246875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23773843246875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23773843246874999999 rfl
  have hInt7 : (0 : Int) * 23773843246875000000 ≤ (199339148212877466043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199339148212877466043 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P07AtanPositive.lo = N3.frac (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7cb9faed816bc343
  have hBridge10 : q11EdgeS002G006082P07AtanPositive.hi = N3.frac (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bf66ae6c357ffde
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1596593921981 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1382430937474887646509158591678300578845521443708525736523929600397481121692510699929377421752545770115946806622792258409013026850728155203764694171384978296052645888 rfl
  have hInt13 : (63810063487808538323926278368548799605102939527704107083174913943484100694486208664291492563277770569498979931239308524911094726581204839736558177058169937561407446063 : Int) * 1099511627776 < ((1596593921981 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42561057640332571748048356163332066996918729598898857229241922039079040745537596287045368957152140430163554478490883156692691368297253348428060611428615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P07AtanPositive.lo) = N3.frac (1596593921981) 1099511627776 := root129_rdn_cert (1596593921981 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1596593921983 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8723670101380648971477199878319538525842513496538523466515827111414829850503775616499806190911072015473112998629577398295327499855329615709417991466226466087675887615 rfl
  have hInt17 : (63810063487855181512089233653700206425800579965353969482928458485571064168216723580420853146189697668936926832806534854806879292537285625852914446329204225267554853841 : Int) * 1099511627776 ≤ (1596593921983 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35219818476426810423080314876690829049921737546068859499250024528061692016726331370474940187993614184806388286484098016806376895292651887922407314133773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G006082P07AtanPositive.hi) = N3.frac (1596593921983) 1099511627776 := root129_rup_cert (1596593921983 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P07AtanValue.lo = N3.frac (1596593921981) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G006082P07AtanValue.hi = N3.frac (1596593921983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596593921981 : Int) * 1099511627776 = (1596593921981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P07AtanPositive.lo) = q11EdgeS002G006082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596593921983 : Int) * 1099511627776 = (1596593921983 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P07AtanPositive.hi) = q11EdgeS002G006082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P07 : EV := ⟨⟨((-810858084807 : Rat) / 1099511627776), ((-202714521201 : Rat) / 274877906944)⟩, ⟨((541415495637 : Rat) / 2199023255552), ((67676936955 : Rat) / 274877906944)⟩, ⟨((1596593921981 : Rat) / 1099511627776), ((1596593921983 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G006082P07AtU_exact : edge q11EdgeS002G006082P07U q11EdgeS002G006082Y = q11EdgeS002G006082P07 := by
  refine q11Edge082_exact q11EdgeS002G006082P07U q11EdgeS002G006082Y q11EdgeS002G006082P07LogArgument q11EdgeS002G006082P07AtanArgument q11EdgeS002G006082P07LogValue q11EdgeS002G006082P07AtanValue q11EdgeS002G006082P07
    q11EdgeS002G006082P07LogArgument_exact q11EdgeS002G006082P07AtanArgument_exact q11EdgeS002G006082P07LogValue_exact q11EdgeS002G006082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P07U = N3.frac (199339148212877466043) (156939775554518925625) := rfl
  have hBridge5 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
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
  have hInt17 : 0 < (156939775554518925625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156939775554518925624 rfl
  have hInt18 : (0 : Int) * 156939775554518925625 ≤ (199339148212877466043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199339148212877466043 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P07LogValue.lo = N3.frac (541415495637) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082P07LogValue.hi = N3.frac (67676936955) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541415495637 : Int) * (2199023255552 : Int) = (541415495637 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.lo) = N3.frac (541415495637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (67676936955 : Int) * (274877906944 : Int) = (67676936955 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.hi) = N3.frac (67676936955) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P07AtanValue.lo = N3.frac (1596593921981) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G006082P07AtanValue.hi = N3.frac (1596593921983) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541415495637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657607759915 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1657607759915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156939775554518925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69022843233099678778616971264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199339148212877466043 : Int) * (-1657607759915 : Int) * (69022843233099678778616971264000 : Int) = (-66085223786502398408783741813269 : Int) * 156939775554518925625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.lo) - (1 : Rat))) = N3.frac (-66085223786502398408783741813269) (69022843233099678778616971264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (1596593921981 : Int) * (4313927702068729923663560704 : Int) = (948929340752241686801484375 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P07AtanValue.lo) = N3.frac (948929340752241686801484375) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69022843233099678778616971264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69022843233099678778616971264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-66085223786502398408783741813269 : Int) * 4313927702068729923663560704 + (948929340752241686801484375 : Int) * 69022843233099678778616971264000) * (69022843233099678778616971264000 : Int) = (-50902354334466531419959991813269 : Int) * 69022843233099678778616971264000 * 4313927702068729923663560704 := rfl
  have hBridge57 : ((q11EdgeS002G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P07AtanValue.lo)) = N3.frac (-50902354334466531419959991813269) (69022843233099678778616971264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((67676936955 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-207200969989 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.hi) - (1 : Rat)) = N3.frac (-207200969989) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156939775554518925625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43139277020687299236635607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199339148212877466043 : Int) * (-207200969989 : Int) * (43139277020687299236635607040000 : Int) = (-41303264866489246824910009583527 : Int) * 156939775554518925625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.hi) - (1 : Rat))) = N3.frac (-41303264866489246824910009583527) (43139277020687299236635607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (1596593921983 : Int) * (4313927702068729923663560704 : Int) = (948929340753430378963828125 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P07AtanValue.hi) = N3.frac (948929340753430378963828125) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43139277020687299236635607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2537604530628664660978565120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41303264866489246824910009583527 : Int) * 4313927702068729923663560704 + (948929340753430378963828125 : Int) * 43139277020687299236635607040000) * (2537604530628664660978565120000 : Int) = (-1871410085820879002074807549031 : Int) * 43139277020687299236635607040000 * 4313927702068729923663560704 := rfl
  have hBridge77 : ((q11EdgeS002G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P07AtanValue.hi)) = N3.frac (-1871410085820879002074807549031) (2537604530628664660978565120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69022843233099678778616971264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-810858084807 : Int) * 69022843233099678778616971264000 ≤ (-50902354334466531419959991813269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4980302403399007950961960288256 rfl
  have hInt80 : (-50902354334466531419959991813269 : Int) * 1099511627776 < ((-810858084807 : Int)+1) * 69022843233099678778616971264000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64042540829700670827655010975743 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P07AtanValue.lo))) = N3.frac (-810858084807) 1099511627776 := root129_rdn_cert (-810858084807 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2537604530628664660978565120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-810858084804 : Int)-1) * 2537604530628664660978565120000 < (-1871410085820879002074807549031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711460897253800803167260114943 rfl
  have hInt84 : (-1871410085820879002074807549031 : Int) * 1099511627776 ≤ (-810858084804 : Int) * 2537604530628664660978565120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1826143633374863857811305005056 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P07AtanValue.hi))) = N3.frac (-810858084804) 1099511627776 := root129_rup_cert (-810858084804 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P07.g.lo = N3.frac (-810858084807) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-810858084807 : Int) * 1099511627776 = (-810858084807 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P07AtanValue.lo))) = q11EdgeS002G006082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P07.g.hi = N3.frac (-202714521201) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-810858084804 : Int) * 274877906944 = (-202714521201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P07AtanValue.hi))) = q11EdgeS002G006082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P07.l.lo = N3.frac (541415495637) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541415495637 : Int) * 2199023255552 = (541415495637 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.lo) = q11EdgeS002G006082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P07.l.hi = N3.frac (67676936955) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (67676936955 : Int) * 274877906944 = (67676936955 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P07LogValue.hi) = q11EdgeS002G006082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P07.a.lo = N3.frac (1596593921981) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1596593921981 : Int) * 1099511627776 = (1596593921981 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G006082P07AtanValue.lo = q11EdgeS002G006082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P07.a.hi = N3.frac (1596593921983) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1596593921983 : Int) * 1099511627776 = (1596593921983 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G006082P07AtanValue.hi = q11EdgeS002G006082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P07_exact : edge (q11EdgeS002G006082X - pinnedEdge 7) q11EdgeS002G006082Y = q11EdgeS002G006082P07 := by
  rw [q11EdgeS002G006082P07U_exact]
  exact q11EdgeS002G006082P07AtU_exact

end Li2Lean.P0.Q11Data
end
