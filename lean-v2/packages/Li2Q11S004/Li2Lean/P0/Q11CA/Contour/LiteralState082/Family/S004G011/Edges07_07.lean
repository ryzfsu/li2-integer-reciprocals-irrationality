/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G011.Coordinates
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
def q11EdgeS004G011082P07U : Rat := ((715675504815139273723 : Rat) / 691812653062155525625)
def q11EdgeS004G011082P07LogArgument : Rat := ((731174074394435557724545060849659918280729 : Rat) / 478604746936898367166344775615720031640625)
def q11EdgeS004G011082P07AtanArgument : Rat := ((715675504815139273723 : Rat) / 467955816506250000000)
theorem q11EdgeS004G011082P07U_exact : q11EdgeS004G011082X - pinnedEdge 7 = q11EdgeS004G011082P07U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (691812653062155525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (36 : Int) * 5534501224497244205000) * (691812653062155525625 : Int) = (715675504815139273723 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 7) = N3.frac (715675504815139273723) (691812653062155525625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P07U = N3.frac (715675504815139273723) (691812653062155525625) := rfl
  have hInt9 : (691812653062155525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (691812653062155525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (715675504815139273723 : Int) * 691812653062155525625 = (715675504815139273723 : Int) * 691812653062155525625 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 7) = q11EdgeS004G011082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P07LogArgument_exact : q11EdgeS004G011082P07U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P07LogArgument := by
  have hBridge1 : q11EdgeS004G011082P07U = N3.frac (715675504815139273723) (691812653062155525625) := rfl
  have hInt2 : (691812653062155525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (691812653062155525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (478604746936898367166344775615720031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (715675504815139273723 : Int) * (715675504815139273723 : Int) * (478604746936898367166344775615720031640625 : Int) = (512191428192404437768255998349659918280729 : Int) * 691812653062155525625 * 691812653062155525625 := rfl
  have hBridge6 : (q11EdgeS004G011082P07U * q11EdgeS004G011082P07U) = N3.frac (512191428192404437768255998349659918280729) (478604746936898367166344775615720031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07U ^ 2) = (q11EdgeS004G011082P07U * q11EdgeS004G011082P07U) := pow_two q11EdgeS004G011082P07U
  have hBridge8 : (q11EdgeS004G011082P07U ^ 2) = N3.frac (512191428192404437768255998349659918280729) (478604746936898367166344775615720031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt10 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748729306410000000 : Int) * (748729306410000000 : Int) * (1225228152158459819945842625576243281 : Int) = (560595574277199667088100000000000000 : Int) * 1106900244899448841 * 1106900244899448841 := rfl
  have hBridge14 : (q11EdgeS004G011082Y * q11EdgeS004G011082Y) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G011082Y ^ 2) = (q11EdgeS004G011082Y * q11EdgeS004G011082Y) := pow_two q11EdgeS004G011082Y
  have hBridge16 : (q11EdgeS004G011082Y ^ 2) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := hBridge15.trans hBridge14
  have hInt17 : (478604746936898367166344775615720031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (478604746936898367166344775615720031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((512191428192404437768255998349659918280729 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 478604746936898367166344775615720031640625) * (478604746936898367166344775615720031640625 : Int) = (731174074394435557724545060849659918280729 : Int) * 478604746936898367166344775615720031640625 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P07U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (731174074394435557724545060849659918280729) (478604746936898367166344775615720031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P07LogArgument = N3.frac (731174074394435557724545060849659918280729) (478604746936898367166344775615720031640625) := rfl
  have hInt23 : (478604746936898367166344775615720031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (478604746936898367166344775615720031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (731174074394435557724545060849659918280729 : Int) * 478604746936898367166344775615720031640625 = (731174074394435557724545060849659918280729 : Int) * 478604746936898367166344775615720031640625 := rfl
  have hBridge26 : ((q11EdgeS004G011082P07U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P07AtanArgument_exact : q11EdgeS004G011082P07U / q11EdgeS004G011082Y = q11EdgeS004G011082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P07U = N3.frac (715675504815139273723) (691812653062155525625) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (691812653062155525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (467955816506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (715675504815139273723 : Int) * 1106900244899448841 * (467955816506250000000 : Int) = (715675504815139273723 : Int) * 691812653062155525625 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P07U / q11EdgeS004G011082Y) = N3.frac (715675504815139273723) (467955816506250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P07AtanArgument = N3.frac (715675504815139273723) (467955816506250000000) := rfl
  have hInt10 : (467955816506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (467955816506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (715675504815139273723 : Int) * 467955816506250000000 = (715675504815139273723 : Int) * 467955816506250000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P07U / q11EdgeS004G011082Y) = q11EdgeS004G011082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P07LogK : Int := 1
def q11EdgeS004G011082P07LogDown : Rat := ((209968246729 : Rat) / 274877906944)
def q11EdgeS004G011082P07LogUp : Rat := ((839872986917 : Rat) / 1099511627776)
def q11EdgeS004G011082P07LogY : Rat := ((-64909660215 : Rat) / 484846153673)
theorem q11EdgeS004G011082P07LogK_exact : logRed q11EdgeS004G011082P07LogArgument = q11EdgeS004G011082P07LogK := by
  have hBridge1 : q11EdgeS004G011082P07LogArgument = N3.frac (731174074394435557724545060849659918280729) (478604746936898367166344775615720031640625) := rfl
  have hInt2 : (478604746936898367166344775615720031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-77565957782488586658324442009837435840631 : Int) * 731174074394435557724545060849659918280729 + (118499069950943136773813843979931854503328 : Int) * 478604746936898367166344775615720031640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P07LogArgument.num = (731174074394435557724545060849659918280729 : Int) ∧ q11EdgeS004G011082P07LogArgument.den = (478604746936898367166344775615720031640625 : Nat) := N3.canonical hInt2 (-77565957782488586658324442009837435840631) (118499069950943136773813843979931854503328) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 731174074394435557724545060849659918280729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (731174074394435557724545060849659918280729 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 731174074394435557724545060849659918280729 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 478604746936898367166344775615720031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (478604746936898367166344775615720031640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 478604746936898367166344775615720031640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (478604746936898367166344775615720031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (957209493873796734332689551231440063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (731174074394435557724545060849659918280729 : Int) * 1 * (957209493873796734332689551231440063281250 : Int) = (731174074394435557724545060849659918280729 : Int) * 478604746936898367166344775615720031640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P07LogArgument / pow2z (1 : Int)) = N3.frac (731174074394435557724545060849659918280729) (957209493873796734332689551231440063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (957209493873796734332689551231440063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957209493873796734332689551231440063281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (731174074394435557724545060849659918280729 : Int) * 3 ≤ (4 : Int) * 957209493873796734332689551231440063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1635315752311880264157123022376780498282813 rfl
  have hBridge42 : (q11EdgeS004G011082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (957209493873796734332689551231440063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957209493873796734332689551231440063281249 rfl
  have hInt45 : (2 : Int) * 957209493873796734332689551231440063281250 ≤ (731174074394435557724545060849659918280729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279103235435713204508256080086099628279687 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 731174074394435557724545060849659918280729 : Int) - (Nat.log2 478604746936898367166344775615720031640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G011082P07LogDown_exact : rdn (q11EdgeS004G011082P07LogArgument / pow2z q11EdgeS004G011082P07LogK) = q11EdgeS004G011082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogArgument = N3.frac (731174074394435557724545060849659918280729) (478604746936898367166344775615720031640625) := rfl
  have hInt10 : (478604746936898367166344775615720031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957209493873796734332689551231440063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731174074394435557724545060849659918280729 : Int) * 1 * (957209493873796734332689551231440063281250 : Int) = (731174074394435557724545060849659918280729 : Int) * 478604746936898367166344775615720031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P07LogArgument / pow2z q11EdgeS004G011082P07LogK) = N3.frac (731174074394435557724545060849659918280729) (957209493873796734332689551231440063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (957209493873796734332689551231440063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (839872986916 : Int) * 957209493873796734332689551231440063281250 ≤ (731174074394435557724545060849659918280729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897694741006451031377374408815988843803704 rfl
  have hInt18 : (731174074394435557724545060849659918280729 : Int) * 1099511627776 < ((839872986916 : Int)+1) * 957209493873796734332689551231440063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59514752867345702955315142415451219477545 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P07LogArgument / pow2z q11EdgeS004G011082P07LogK)) = N3.frac (839872986916) 1099511627776 := root129_rdn_cert (839872986916 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P07LogDown = N3.frac (209968246729) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (839872986916 : Int) * 274877906944 = (209968246729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P07LogArgument / pow2z q11EdgeS004G011082P07LogK)) = q11EdgeS004G011082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P07LogUp_exact : rup (q11EdgeS004G011082P07LogArgument / pow2z q11EdgeS004G011082P07LogK) = q11EdgeS004G011082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogArgument = N3.frac (731174074394435557724545060849659918280729) (478604746936898367166344775615720031640625) := rfl
  have hInt10 : (478604746936898367166344775615720031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957209493873796734332689551231440063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731174074394435557724545060849659918280729 : Int) * 1 * (957209493873796734332689551231440063281250 : Int) = (731174074394435557724545060849659918280729 : Int) * 478604746936898367166344775615720031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P07LogArgument / pow2z q11EdgeS004G011082P07LogK) = N3.frac (731174074394435557724545060849659918280729) (957209493873796734332689551231440063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (957209493873796734332689551231440063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((839872986917 : Int)-1) * 957209493873796734332689551231440063281250 < (731174074394435557724545060849659918280729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897694741006451031377374408815988843803703 rfl
  have hInt18 : (731174074394435557724545060849659918280729 : Int) * 1099511627776 ≤ (839872986917 : Int) * 957209493873796734332689551231440063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59514752867345702955315142415451219477546 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P07LogArgument / pow2z q11EdgeS004G011082P07LogK)) = N3.frac (839872986917) 1099511627776 := root129_rup_cert (839872986917 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P07LogUp = N3.frac (839872986917) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (839872986917 : Int) * 1099511627776 = (839872986917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P07LogArgument / pow2z q11EdgeS004G011082P07LogK)) = q11EdgeS004G011082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P07LogY_exact : logCoordinate q11EdgeS004G011082P07LogDown = q11EdgeS004G011082P07LogY := by
  have hBridge1 : q11EdgeS004G011082P07LogDown = N3.frac (209968246729) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((209968246729 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64909660215 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P07LogDown - (1 : Rat)) = N3.frac (-64909660215) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((209968246729 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (484846153673 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P07LogDown + (1 : Rat)) = N3.frac (484846153673) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-64909660215 : Int) * 274877906944 * (484846153673 : Int) = (-64909660215 : Int) * 274877906944 * (484846153673 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P07LogDown - (1 : Rat)) / (q11EdgeS004G011082P07LogDown + (1 : Rat))) = N3.frac (-64909660215) (484846153673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P07LogDown = ((q11EdgeS004G011082P07LogDown - (1 : Rat)) / (q11EdgeS004G011082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P07LogDown = N3.frac (-64909660215) (484846153673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt23 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-64909660215 : Int) * 484846153673 = (-64909660215 : Int) * 484846153673 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P07LogDown = q11EdgeS004G011082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P07LogH0 : Rat := ((7944146195144126234076098040948014055619424926204498393763806429323645211123908568260178156166264654102142371339968964 : Rat) / 7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139)
def q11EdgeS004G011082P07LogH1 : Rat := ((33957029532521735825699701004230082052359450116288628050691639138685883741808785880779544293931 : Rat) / 100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473)
def q11EdgeS004G011082P07LogH2 : Rat := ((144750031400819784163184146528072237328352179241512834890049481482643104 : Rat) / 714473980611954075851979808620052493207693488735985338228057543500429895)
def q11EdgeS004G011082P07LogH3 : Rat := ((88066415167564854003536770147519751100631172593 : Rat) / 607866911611786687720572387530905617302058313451)
def q11EdgeS004G011082P07LogH4 : Rat := ((2623753095949566429916244 : Rat) / 23272503480418730807701971)
def q11EdgeS004G011082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P07LogP1 : Rat := ((4213263989226753846225 : Rat) / 235075792731502331390929)
def q11EdgeS004G011082P07LogP2 : Rat := ((17751593442914939750385489489827830946750625 : Rat) / 55260628328344244338233853411900510663823483041)
def q11EdgeS004G011082P07LogP3 : Rat := ((74792149404427284930207284299543633106171958555967912384672640625 : Rat) / 12990436011126437742763269247637318058321699795199733422328318972735089)
def q11EdgeS004G011082P07LogP4 : Rat := ((315119069762540684310373459146010760901896100444494781678655373359759286124245937890625 : Rat) / 3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681)
def q11EdgeS004G011082P07LogP5 : Rat := ((1327679828949145907439813992156670525441963845722060547616213778390600509831221608662933972847656682119140625 : Rat) / 717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649)
def q11EdgeS004G011082P07LogP6 : Rat := ((5593865612534172671892464412452724036402431605054766428183883046523049733578834927649865572238387739744221271588290445410400390625 : Rat) / 168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921)
theorem q11EdgeS004G011082P07LogH6_exact : hsum (q11EdgeS004G011082P07LogY ^ 2) 6 0 = q11EdgeS004G011082P07LogH6 := by
  have hBridge1 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt2 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge6 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge8 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P07LogH5_exact : hsum (q11EdgeS004G011082P07LogY ^ 2) 5 1 = q11EdgeS004G011082P07LogH5 := by
  have hBridge1 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt2 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge6 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge8 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4213263989226753846225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 235075792731502331390929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH6)) = q11EdgeS004G011082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 5 0 q11EdgeS004G011082P07LogH6 q11EdgeS004G011082P07LogH5 q11EdgeS004G011082P07LogH6_exact hBridge32
theorem q11EdgeS004G011082P07LogH4_exact : hsum (q11EdgeS004G011082P07LogY ^ 2) 4 2 = q11EdgeS004G011082P07LogH4 := by
  have hBridge1 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt2 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge6 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge8 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogH4 = N3.frac (2623753095949566429916244) (23272503480418730807701971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2585833720046525645300219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4213263989226753846225 : Int) * (1 : Int) * (2585833720046525645300219 : Int) = (4213263989226753846225 : Int) * 235075792731502331390929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH5) = N3.frac (4213263989226753846225) (2585833720046525645300219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2585833720046525645300219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23272503480418730807701971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2585833720046525645300219 + (4213263989226753846225 : Int) * 9) * (23272503480418730807701971 : Int) = (2623753095949566429916244 : Int) * 9 * 2585833720046525645300219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH5)) = N3.frac (2623753095949566429916244) (23272503480418730807701971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23272503480418730807701971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23272503480418730807701971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2623753095949566429916244 : Int) * 23272503480418730807701971 = (2623753095949566429916244 : Int) * 23272503480418730807701971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH5)) = q11EdgeS004G011082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 4 1 q11EdgeS004G011082P07LogH5 q11EdgeS004G011082P07LogH4 q11EdgeS004G011082P07LogH5_exact hBridge32
theorem q11EdgeS004G011082P07LogH3_exact : hsum (q11EdgeS004G011082P07LogY ^ 2) 3 3 = q11EdgeS004G011082P07LogH3 := by
  have hBridge1 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt2 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge6 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge8 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogH3 = N3.frac (88066415167564854003536770147519751100631172593) (607866911611786687720572387530905617302058313451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P07LogH4 = N3.frac (2623753095949566429916244) (23272503480418730807701971) := rfl
  have hInt19 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23272503480418730807701971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (607866911611786687720572387530905617302058313451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4213263989226753846225 : Int) * (2623753095949566429916244 : Int) * (607866911611786687720572387530905617302058313451 : Int) = (1228284937309612900597857643104662914622842100 : Int) * 235075792731502331390929 * 23272503480418730807701971 := rfl
  have hBridge23 : ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH4) = N3.frac (1228284937309612900597857643104662914622842100) (607866911611786687720572387530905617302058313451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (607866911611786687720572387530905617302058313451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (607866911611786687720572387530905617302058313451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 607866911611786687720572387530905617302058313451 + (1228284937309612900597857643104662914622842100 : Int) * 7) * (607866911611786687720572387530905617302058313451 : Int) = (88066415167564854003536770147519751100631172593 : Int) * 7 * 607866911611786687720572387530905617302058313451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH4)) = N3.frac (88066415167564854003536770147519751100631172593) (607866911611786687720572387530905617302058313451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (607866911611786687720572387530905617302058313451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (607866911611786687720572387530905617302058313451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88066415167564854003536770147519751100631172593 : Int) * 607866911611786687720572387530905617302058313451 = (88066415167564854003536770147519751100631172593 : Int) * 607866911611786687720572387530905617302058313451 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH4)) = q11EdgeS004G011082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 3 2 q11EdgeS004G011082P07LogH4 q11EdgeS004G011082P07LogH3 q11EdgeS004G011082P07LogH4_exact hBridge32
theorem q11EdgeS004G011082P07LogH2_exact : hsum (q11EdgeS004G011082P07LogY ^ 2) 2 4 = q11EdgeS004G011082P07LogH2 := by
  have hBridge1 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt2 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge6 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge8 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogH2 = N3.frac (144750031400819784163184146528072237328352179241512834890049481482643104) (714473980611954075851979808620052493207693488735985338228057543500429895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P07LogH3 = N3.frac (88066415167564854003536770147519751100631172593) (607866911611786687720572387530905617302058313451) := rfl
  have hInt19 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (607866911611786687720572387530905617302058313451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142894796122390815170395961724010498641538697747197067645611508700085979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4213263989226753846225 : Int) * (88066415167564854003536770147519751100631172593 : Int) * (142894796122390815170395961724010498641538697747197067645611508700085979 : Int) = (371047055685793798557636960812347737362696298863153448887594556511425 : Int) * 235075792731502331390929 * 607866911611786687720572387530905617302058313451 := rfl
  have hBridge23 : ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH3) = N3.frac (371047055685793798557636960812347737362696298863153448887594556511425) (142894796122390815170395961724010498641538697747197067645611508700085979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142894796122390815170395961724010498641538697747197067645611508700085979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (714473980611954075851979808620052493207693488735985338228057543500429895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142894796122390815170395961724010498641538697747197067645611508700085979 + (371047055685793798557636960812347737362696298863153448887594556511425 : Int) * 5) * (714473980611954075851979808620052493207693488735985338228057543500429895 : Int) = (144750031400819784163184146528072237328352179241512834890049481482643104 : Int) * 5 * 142894796122390815170395961724010498641538697747197067645611508700085979 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH3)) = N3.frac (144750031400819784163184146528072237328352179241512834890049481482643104) (714473980611954075851979808620052493207693488735985338228057543500429895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (714473980611954075851979808620052493207693488735985338228057543500429895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (714473980611954075851979808620052493207693488735985338228057543500429895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144750031400819784163184146528072237328352179241512834890049481482643104 : Int) * 714473980611954075851979808620052493207693488735985338228057543500429895 = (144750031400819784163184146528072237328352179241512834890049481482643104 : Int) * 714473980611954075851979808620052493207693488735985338228057543500429895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH3)) = q11EdgeS004G011082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 2 3 q11EdgeS004G011082P07LogH3 q11EdgeS004G011082P07LogH2 q11EdgeS004G011082P07LogH3_exact hBridge32
theorem q11EdgeS004G011082P07LogH1_exact : hsum (q11EdgeS004G011082P07LogY ^ 2) 1 5 = q11EdgeS004G011082P07LogH1 := by
  have hBridge1 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt2 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge6 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge8 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogH1 = N3.frac (33957029532521735825699701004230082052359450116288628050691639138685883741808785880779544293931) (100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P07LogH2 = N3.frac (144750031400819784163184146528072237328352179241512834890049481482643104) (714473980611954075851979808620052493207693488735985338228057543500429895) := rfl
  have hInt19 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (714473980611954075851979808620052493207693488735985338228057543500429895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33591107475677426316866807999338380562322814817134557509086886002731104973691303023532960684491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4213263989226753846225 : Int) * (144750031400819784163184146528072237328352179241512834890049481482643104 : Int) * (33591107475677426316866807999338380562322814817134557509086886002731104973691303023532960684491 : Int) = (121974018948103169610964334963900496678878433051356847201584378651592922705827619082194536480 : Int) * 235075792731502331390929 * 714473980611954075851979808620052493207693488735985338228057543500429895 := rfl
  have hBridge23 : ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH2) = N3.frac (121974018948103169610964334963900496678878433051356847201584378651592922705827619082194536480) (33591107475677426316866807999338380562322814817134557509086886002731104973691303023532960684491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33591107475677426316866807999338380562322814817134557509086886002731104973691303023532960684491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33591107475677426316866807999338380562322814817134557509086886002731104973691303023532960684491 + (121974018948103169610964334963900496678878433051356847201584378651592922705827619082194536480 : Int) * 3) * (100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473 : Int) = (33957029532521735825699701004230082052359450116288628050691639138685883741808785880779544293931 : Int) * 3 * 33591107475677426316866807999338380562322814817134557509086886002731104973691303023532960684491 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH2)) = N3.frac (33957029532521735825699701004230082052359450116288628050691639138685883741808785880779544293931) (100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33957029532521735825699701004230082052359450116288628050691639138685883741808785880779544293931 : Int) * 100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473 = (33957029532521735825699701004230082052359450116288628050691639138685883741808785880779544293931 : Int) * 100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH2)) = q11EdgeS004G011082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 1 4 q11EdgeS004G011082P07LogH2 q11EdgeS004G011082P07LogH1 q11EdgeS004G011082P07LogH2_exact hBridge32
theorem q11EdgeS004G011082P07LogH0_exact : hsum (q11EdgeS004G011082P07LogY ^ 2) 0 6 = q11EdgeS004G011082P07LogH0 := by
  have hBridge1 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt2 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge6 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge8 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P07LogH0 = N3.frac (7944146195144126234076098040948014055619424926204498393763806429323645211123908568260178156166264654102142371339968964) (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P07LogH1 = N3.frac (33957029532521735825699701004230082052359450116288628050691639138685883741808785880779544293931) (100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473) := rfl
  have hInt19 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4213263989226753846225 : Int) * (33957029532521735825699701004230082052359450116288628050691639138685883741808785880779544293931 : Int) * (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 : Int) = (47689976570161073655688982763693508262087649919673528682096273219710321399383433868622812752804716506903535391586825 : Int) * 235075792731502331390929 * 100773322427032278950600423998015141686968444451403672527260658008193314921073909070598882053473 := rfl
  have hBridge23 : ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH1) = N3.frac (47689976570161073655688982763693508262087649919673528682096273219710321399383433868622812752804716506903535391586825) (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 + (47689976570161073655688982763693508262087649919673528682096273219710321399383433868622812752804716506903535391586825 : Int) * 1) * (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 : Int) = (7944146195144126234076098040948014055619424926204498393763806429323645211123908568260178156166264654102142371339968964 : Int) * 1 * 7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH1)) = N3.frac (7944146195144126234076098040948014055619424926204498393763806429323645211123908568260178156166264654102142371339968964) (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7944146195144126234076098040948014055619424926204498393763806429323645211123908568260178156166264654102142371339968964 : Int) * 7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 = (7944146195144126234076098040948014055619424926204498393763806429323645211123908568260178156166264654102142371339968964 : Int) * 7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P07LogY ^ 2) * q11EdgeS004G011082P07LogH1)) = q11EdgeS004G011082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 0 5 q11EdgeS004G011082P07LogH1 q11EdgeS004G011082P07LogH0 q11EdgeS004G011082P07LogH1_exact hBridge32
theorem q11EdgeS004G011082P07LogP0_exact : (q11EdgeS004G011082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P07LogP0 := by
  have hBridge1 : q11EdgeS004G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P07LogP1_exact : (q11EdgeS004G011082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P07LogP1 := by
  have hBridge1 : q11EdgeS004G011082P07LogP1 = N3.frac (4213263989226753846225) (235075792731502331390929) := rfl
  have hBridge2 : q11EdgeS004G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt4 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge8 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge10 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4213263989226753846225 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 1 * 235075792731502331390929 := rfl
  have hBridge15 : (q11EdgeS004G011082P07LogP0 * (q11EdgeS004G011082P07LogY ^ 2)) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4213263989226753846225 : Int) * 235075792731502331390929 = (4213263989226753846225 : Int) * 235075792731502331390929 := rfl
  have hBridge19 : (q11EdgeS004G011082P07LogP0 * (q11EdgeS004G011082P07LogY ^ 2)) = q11EdgeS004G011082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 0 q11EdgeS004G011082P07LogP0 q11EdgeS004G011082P07LogP1 q11EdgeS004G011082P07LogP0_exact hBridge19
theorem q11EdgeS004G011082P07LogP2_exact : (q11EdgeS004G011082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P07LogP2 := by
  have hBridge1 : q11EdgeS004G011082P07LogP2 = N3.frac (17751593442914939750385489489827830946750625) (55260628328344244338233853411900510663823483041) := rfl
  have hBridge2 : q11EdgeS004G011082P07LogP1 = N3.frac (4213263989226753846225) (235075792731502331390929) := rfl
  have hBridge3 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt4 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge8 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge10 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge9.trans hBridge8
  have hInt11 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55260628328344244338233853411900510663823483041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4213263989226753846225 : Int) * (4213263989226753846225 : Int) * (55260628328344244338233853411900510663823483041 : Int) = (17751593442914939750385489489827830946750625 : Int) * 235075792731502331390929 * 235075792731502331390929 := rfl
  have hBridge15 : (q11EdgeS004G011082P07LogP1 * (q11EdgeS004G011082P07LogY ^ 2)) = N3.frac (17751593442914939750385489489827830946750625) (55260628328344244338233853411900510663823483041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55260628328344244338233853411900510663823483041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55260628328344244338233853411900510663823483041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17751593442914939750385489489827830946750625 : Int) * 55260628328344244338233853411900510663823483041 = (17751593442914939750385489489827830946750625 : Int) * 55260628328344244338233853411900510663823483041 := rfl
  have hBridge19 : (q11EdgeS004G011082P07LogP1 * (q11EdgeS004G011082P07LogY ^ 2)) = q11EdgeS004G011082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 1 q11EdgeS004G011082P07LogP1 q11EdgeS004G011082P07LogP2 q11EdgeS004G011082P07LogP1_exact hBridge19
theorem q11EdgeS004G011082P07LogP3_exact : (q11EdgeS004G011082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P07LogP3 := by
  have hBridge1 : q11EdgeS004G011082P07LogP3 = N3.frac (74792149404427284930207284299543633106171958555967912384672640625) (12990436011126437742763269247637318058321699795199733422328318972735089) := rfl
  have hBridge2 : q11EdgeS004G011082P07LogP2 = N3.frac (17751593442914939750385489489827830946750625) (55260628328344244338233853411900510663823483041) := rfl
  have hBridge3 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt4 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge8 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge10 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge9.trans hBridge8
  have hInt11 : (55260628328344244338233853411900510663823483041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12990436011126437742763269247637318058321699795199733422328318972735089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17751593442914939750385489489827830946750625 : Int) * (4213263989226753846225 : Int) * (12990436011126437742763269247637318058321699795199733422328318972735089 : Int) = (74792149404427284930207284299543633106171958555967912384672640625 : Int) * 55260628328344244338233853411900510663823483041 * 235075792731502331390929 := rfl
  have hBridge15 : (q11EdgeS004G011082P07LogP2 * (q11EdgeS004G011082P07LogY ^ 2)) = N3.frac (74792149404427284930207284299543633106171958555967912384672640625) (12990436011126437742763269247637318058321699795199733422328318972735089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12990436011126437742763269247637318058321699795199733422328318972735089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12990436011126437742763269247637318058321699795199733422328318972735089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74792149404427284930207284299543633106171958555967912384672640625 : Int) * 12990436011126437742763269247637318058321699795199733422328318972735089 = (74792149404427284930207284299543633106171958555967912384672640625 : Int) * 12990436011126437742763269247637318058321699795199733422328318972735089 := rfl
  have hBridge19 : (q11EdgeS004G011082P07LogP2 * (q11EdgeS004G011082P07LogY ^ 2)) = q11EdgeS004G011082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 2 q11EdgeS004G011082P07LogP2 q11EdgeS004G011082P07LogP3 q11EdgeS004G011082P07LogP2_exact hBridge19
theorem q11EdgeS004G011082P07LogP4_exact : (q11EdgeS004G011082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P07LogP4 := by
  have hBridge1 : q11EdgeS004G011082P07LogP4 = N3.frac (315119069762540684310373459146010760901896100444494781678655373359759286124245937890625) (3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681) := rfl
  have hBridge2 : q11EdgeS004G011082P07LogP3 = N3.frac (74792149404427284930207284299543633106171958555967912384672640625) (12990436011126437742763269247637318058321699795199733422328318972735089) := rfl
  have hBridge3 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt4 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge8 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge10 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge9.trans hBridge8
  have hInt11 : (12990436011126437742763269247637318058321699795199733422328318972735089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74792149404427284930207284299543633106171958555967912384672640625 : Int) * (4213263989226753846225 : Int) * (3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681 : Int) = (315119069762540684310373459146010760901896100444494781678655373359759286124245937890625 : Int) * 12990436011126437742763269247637318058321699795199733422328318972735089 * 235075792731502331390929 := rfl
  have hBridge15 : (q11EdgeS004G011082P07LogP3 * (q11EdgeS004G011082P07LogY ^ 2)) = N3.frac (315119069762540684310373459146010760901896100444494781678655373359759286124245937890625) (3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315119069762540684310373459146010760901896100444494781678655373359759286124245937890625 : Int) * 3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681 = (315119069762540684310373459146010760901896100444494781678655373359759286124245937890625 : Int) * 3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681 := rfl
  have hBridge19 : (q11EdgeS004G011082P07LogP3 * (q11EdgeS004G011082P07LogY ^ 2)) = q11EdgeS004G011082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 3 q11EdgeS004G011082P07LogP3 q11EdgeS004G011082P07LogP4 q11EdgeS004G011082P07LogP3_exact hBridge19
theorem q11EdgeS004G011082P07LogP5_exact : (q11EdgeS004G011082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P07LogP5 := by
  have hBridge1 : q11EdgeS004G011082P07LogP5 = N3.frac (1327679828949145907439813992156670525441963845722060547616213778390600509831221608662933972847656682119140625) (717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649) := rfl
  have hBridge2 : q11EdgeS004G011082P07LogP4 = N3.frac (315119069762540684310373459146010760901896100444494781678655373359759286124245937890625) (3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681) := rfl
  have hBridge3 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt4 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge8 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge10 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge9.trans hBridge8
  have hInt11 : (3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315119069762540684310373459146010760901896100444494781678655373359759286124245937890625 : Int) * (4213263989226753846225 : Int) * (717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649 : Int) = (1327679828949145907439813992156670525441963845722060547616213778390600509831221608662933972847656682119140625 : Int) * 3053737043243402392442437090848943687483892256103141591735171454793736815790118456684814607681 * 235075792731502331390929 := rfl
  have hBridge15 : (q11EdgeS004G011082P07LogP4 * (q11EdgeS004G011082P07LogY ^ 2)) = N3.frac (1327679828949145907439813992156670525441963845722060547616213778390600509831221608662933972847656682119140625) (717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1327679828949145907439813992156670525441963845722060547616213778390600509831221608662933972847656682119140625 : Int) * 717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649 = (1327679828949145907439813992156670525441963845722060547616213778390600509831221608662933972847656682119140625 : Int) * 717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649 := rfl
  have hBridge19 : (q11EdgeS004G011082P07LogP4 * (q11EdgeS004G011082P07LogY ^ 2)) = q11EdgeS004G011082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 4 q11EdgeS004G011082P07LogP4 q11EdgeS004G011082P07LogP5 q11EdgeS004G011082P07LogP4_exact hBridge19
theorem q11EdgeS004G011082P07LogP6_exact : (q11EdgeS004G011082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P07LogP6 := by
  have hBridge1 : q11EdgeS004G011082P07LogP6 = N3.frac (5593865612534172671892464412452724036402431605054766428183883046523049733578834927649865572238387739744221271588290445410400390625) (168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921) := rfl
  have hBridge2 : q11EdgeS004G011082P07LogP5 = N3.frac (1327679828949145907439813992156670525441963845722060547616213778390600509831221608662933972847656682119140625) (717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649) := rfl
  have hBridge3 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hInt4 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge8 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge10 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge9.trans hBridge8
  have hInt11 : (717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1327679828949145907439813992156670525441963845722060547616213778390600509831221608662933972847656682119140625 : Int) * (4213263989226753846225 : Int) * (168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921 : Int) = (5593865612534172671892464412452724036402431605054766428183883046523049733578834927649865572238387739744221271588290445410400390625 : Int) * 717859656233996832765491732562210958850667025116802260461973650554903171793138648581050485764859994326839894177125649 * 235075792731502331390929 := rfl
  have hBridge15 : (q11EdgeS004G011082P07LogP5 * (q11EdgeS004G011082P07LogY ^ 2)) = N3.frac (5593865612534172671892464412452724036402431605054766428183883046523049733578834927649865572238387739744221271588290445410400390625) (168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5593865612534172671892464412452724036402431605054766428183883046523049733578834927649865572238387739744221271588290445410400390625 : Int) * 168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921 = (5593865612534172671892464412452724036402431605054766428183883046523049733578834927649865572238387739744221271588290445410400390625 : Int) * 168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921 := rfl
  have hBridge19 : (q11EdgeS004G011082P07LogP5 * (q11EdgeS004G011082P07LogY ^ 2)) = q11EdgeS004G011082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07LogY ^ 2) 5 q11EdgeS004G011082P07LogP5 q11EdgeS004G011082P07LogP6 q11EdgeS004G011082P07LogP5_exact hBridge19
def q11EdgeS004G011082P07LogPositive : QI := ⟨((116486788935 : Rat) / 274877906944), ((232973577881 : Rat) / 549755813888)⟩
theorem q11EdgeS004G011082P07LogPositive_exact : logPos q11EdgeS004G011082P07LogArgument q11EdgeS004G011082P07LogK = q11EdgeS004G011082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P07LogArgument q11EdgeS004G011082P07LogK q11EdgeS004G011082P07LogDown q11EdgeS004G011082P07LogUp q11EdgeS004G011082P07LogY q11EdgeS004G011082P07LogH0 q11EdgeS004G011082P07LogP6 q11EdgeS004G011082P07LogPositive
    q11EdgeS004G011082P07LogDown_exact q11EdgeS004G011082P07LogUp_exact q11EdgeS004G011082P07LogY_exact q11EdgeS004G011082P07LogH0_exact q11EdgeS004G011082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P07LogDown = N3.frac (209968246729) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G011082P07LogUp = N3.frac (839872986917) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P07LogY = N3.frac (-64909660215) (484846153673) := rfl
  have hBridge7 : q11EdgeS004G011082P07LogH0 = N3.frac (7944146195144126234076098040948014055619424926204498393763806429323645211123908568260178156166264654102142371339968964) (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139) := rfl
  have hBridge8 : q11EdgeS004G011082P07LogP6 = N3.frac (5593865612534172671892464412452724036402431605054766428183883046523049733578834927649865572238387739744221271588290445410400390625) (168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (209968246729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209968246728 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (484846153673 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484846153672 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-64909660215 : Int) * 1 < (0 : Int) * 484846153673 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64909660214 rfl
  have hBridge16 : q11EdgeS004G011082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G011082P07LogY) = N3.frac (64909660215) (484846153673) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-64909660215) (484846153673))
  have hInt18 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-64909660215 : Int) * (7944146195144126234076098040948014055619424926204498393763806429323645211123908568260178156166264654102142371339968964 : Int) * (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 : Int) = (-515651830225090316806947078290962748829300983313635440343721950292430222919264843428495297832117445743534567227231739701885567260 : Int) * 484846153673 * 7896456218573965160420409058184320547357337276284824865081710156103934889724525134391555343413459937595238835948382139 := rfl
  have hBridge22 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0) = N3.frac (-515651830225090316806947078290962748829300983313635440343721950292430222919264843428495297832117445743534567227231739701885567260) (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-515651830225090316806947078290962748829300983313635440343721950292430222919264843428495297832117445743534567227231739701885567260 : Int) * (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 : Int) = (-1031303660450180633613894156581925497658601966627270880687443900584860445838529686856990595664234891487069134454463479403771134520 : Int) * 1 * 3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) = N3.frac (-1031303660450180633613894156581925497658601966627270880687443900584860445838529686856990595664234891487069134454463479403771134520) (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81818480675860964912788810708859530927753654259323465237691524628941522647493554042449022644095847519102743854608446285120482906227273269034447614833833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64909660215 : Int) * (5593865612534172671892464412452724036402431605054766428183883046523049733578834927649865572238387739744221271588290445410400390625 : Int) * (81818480675860964912788810708859530927753654259323465237691524628941522647493554042449022644095847519102743854608446285120482906227273269034447614833833 : Int) = (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375 : Int) * 484846153673 * 168751427759170554934499041467988456989566797089436761595797552043214355714214138864752232422307360452316284069185111398746940114157371837921 := rfl
  have hBridge32 : ((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) = N3.frac (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375) (81818480675860964912788810708859530927753654259323465237691524628941522647493554042449022644095847519102743854608446285120482906227273269034447614833833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (484846153673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-64909660215 : Int) * (-64909660215 : Int) * (235075792731502331390929 : Int) = (4213263989226753846225 : Int) * 484846153673 * 484846153673 := rfl
  have hBridge37 : (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) = N3.frac (4213263989226753846225) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G011082P07LogY ^ 2) = (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogY) := pow_two q11EdgeS004G011082P07LogY
  have hBridge39 : (q11EdgeS004G011082P07LogY ^ 2) = N3.frac (4213263989226753846225) (235075792731502331390929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 235075792731502331390929 - (4213263989226753846225 : Int) * 1) * (235075792731502331390929 : Int) = (230862528742275577544704 : Int) * 1 * 235075792731502331390929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2)) = N3.frac (230862528742275577544704) (235075792731502331390929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (81818480675860964912788810708859530927753654259323465237691524628941522647493554042449022644095847519102743854608446285120482906227273269034447614833833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (235075792731502331390929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (80352047853156060395923184507492739142198518760404336998081953847193889095898444471557304041652903011667003428563591432315259133357254925260133140267008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (230862528742275577544704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375 : Int) * 235075792731502331390929 * (80352047853156060395923184507492739142198518760404336998081953847193889095898444471557304041652903011667003428563591432315259133357254925260133140267008 : Int) = (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375 : Int) * 81818480675860964912788810708859530927753654259323465237691524628941522647493554042449022644095847519102743854608446285120482906227273269034447614833833 * (230862528742275577544704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))) = N3.frac (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375) (80352047853156060395923184507492739142198518760404336998081953847193889095898444471557304041652903011667003428563591432315259133357254925260133140267008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (80352047853156060395923184507492739142198518760404336998081953847193889095898444471557304041652903011667003428563591432315259133357254925260133140267008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375 : Int) * (40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504 : Int) = (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375 : Int) * 1 * 80352047853156060395923184507492739142198518760404336998081953847193889095898444471557304041652903011667003428563591432315259133357254925260133140267008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2)))) = N3.frac (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375) (40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G011082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G011082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G011082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((839872986917 : Int) * 274877906944 - (209968246729 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G011082P07LogUp - q11EdgeS004G011082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (839872986916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (209968246729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (839872986916 : Int) = (1 : Int) * 1099511627776 * (209968246729 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G011082P07LogUp - q11EdgeS004G011082P07LogDown) / q11EdgeS004G011082P07LogDown) = N3.frac (1) (839872986916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1031303660450180633613894156581925497658601966627270880687443900584860445838529686856990595664234891487069134454463479403771134520 : Int) * 40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504 - (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375 : Int) * 3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547) * (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) = (-119044685480340974736862885697678079827805460338342226053579221255772203933590917466244092872114391542880781863687097734974533859258109299872977285119165 : Int) * 3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 * 40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) = N3.frac (-119044685480340974736862885697678079827805460338342226053579221255772203933590917466244092872114391542880781863687097734974533859258109299872977285119165) (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G011082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-119044685480340974736862885697678079827805460338342226053579221255772203933590917466244092872114391542880781863687097734974533859258109299872977285119165 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544) * (210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 : Int) = (89303106946296757887537985998329722699813092399652460212946889362304517049985012620630862817043131859550548986578636945578070420744842599246939452829446442000275187999 : Int) * 441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) + ((q11EdgeS004G011082P07LogK : Rat) * L2.lo)) = N3.frac (89303106946296757887537985998329722699813092399652460212946889362304517049985012620630862817043131859550548986578636945578070420744842599246939452829446442000275187999) (210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1031303660450180633613894156581925497658601966627270880687443900584860445838529686856990595664234891487069134454463479403771134520 : Int) * 40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504 + (363095916197965993208678546031285931954045126483881965319605048089110195372148451069326882784420285166219253748571166184320095582572021484375 : Int) * 3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547) * (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) = (-119044685472352864580507633847087151815117169835353233270933818018740892875630493168056826948589200121623535590030274152505968203203067197056392812462915 : Int) * 3828566425222829189086141747509956278463107023101683455053298334048013234503363421946159019386126685279930158727366923261322446547 * 40176023926578030197961592253746369571099259380202168499040976923596944547949222235778652020826451505833501714281795716157629566678627462630066570133504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) = N3.frac (-119044685472352864580507633847087151815117169835353233270933818018740892875630493168056826948589200121623535590030274152505968203203067197056392812462915) (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (839872986916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-119044685472352864580507633847087151815117169835353233270933818018740892875630493168056826948589200121623535590030274152505968203203067197056392812462915 : Int) * 839872986916 + (1 : Int) * 441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544) * (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) = (-119044685471826670417726972058936138089281152182540788029117189317236950402617133163705878958212835268469012578529788244125228045903882506828230472401731 : Int) * 441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 * 839872986916 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) + ((q11EdgeS004G011082P07LogUp - q11EdgeS004G011082P07LogDown) / q11EdgeS004G011082P07LogDown)) = N3.frac (-119044685471826670417726972058936138089281152182540788029117189317236950402617133163705878958212835268469012578529788244125228045903882506828230472401731) (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G011082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-119044685471826670417726972058936138089281152182540788029117189317236950402617133163705878958212835268469012578529788244125228045903882506828230472401731 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544) * (210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 : Int) = (89303106950356694563362079770232903809576183329920103230593737941576538050114347570456998597343747989905112917751198809197624145134551378544997360864199717913957521121 : Int) * 441936263192358332177577514791210065282091853182223853489450746159566390027441444593565172229090966564168518857099752877733925233464902088930732271468544 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) + ((q11EdgeS004G011082P07LogUp - q11EdgeS004G011082P07LogDown) / q11EdgeS004G011082P07LogDown)) + ((q11EdgeS004G011082P07LogK : Rat) * L2.hi)) = N3.frac (89303106950356694563362079770232903809576183329920103230593737941576538050114347570456998597343747989905112917751198809197624145134551378544997360864199717913957521121) (210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (465947155740 : Int) * 210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 ≤ (89303106946296757887537985998329722699813092399652460212946889362304517049985012620630862817043131859550548986578636945578070420744842599246939452829446442000275187999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161091843865163599787488303816770940548875964405576947175518750086314832760157955895073843980713608181316961090511604318229713233639221590946881068734145396724910260224 rfl
  have hInt115 : (89303106946296757887537985998329722699813092399652460212946889362304517049985012620630862817043131859550548986578636945578070420744842599246939452829446442000275187999 : Int) * 1099511627776 < ((465947155740 : Int)+1) * 210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49639787982388858106635495884543063053195727671212838919838546933436901986508687530660281265854578847648282657723980359339640458160372376934670803265854603275089739775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) + ((q11EdgeS004G011082P07LogK : Rat) * L2.lo))) = N3.frac (465947155740) 1099511627776 := root129_rdn_cert (465947155740 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((465947155762 : Int)-1) * 210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 < (89303106950356694563362079770232903809576183329920103230593737941576538050114347570456998597343747989905112917751198809197624145134551378544997360864199717913957521121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199675158169393753396218825557327099369048712468758613684988295616988980291820283940983569904650472567247965393959956775685257814453329404235175335135461157868610256895 rfl
  have hInt119 : (89303106950356694563362079770232903809576183329920103230593737941576538050114347570456998597343747989905112917751198809197624145134551378544997360864199717913957521121 : Int) * 1099511627776 ≤ (465947155762 : Int) * 210731631847552457894123799701314003602071692076789786095357297019751734746666643425734125246568187028965243748235584677569353691799593967881551872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11056473678158704497904974143986904233022979608031172410369001402762754454846359484750555341917714461717278354275627901884095877346264563646376536864538842131389743104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) + ((q11EdgeS004G011082P07LogUp - q11EdgeS004G011082P07LogDown) / q11EdgeS004G011082P07LogDown)) + ((q11EdgeS004G011082P07LogK : Rat) * L2.hi))) = N3.frac (465947155762) 1099511627776 := root129_rup_cert (465947155762 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G011082P07LogPositive.lo = N3.frac (116486788935) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G011082P07LogPositive.hi = N3.frac (232973577881) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (465947155740 : Int) * 274877906944 = (116486788935 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) + ((q11EdgeS004G011082P07LogK : Rat) * L2.lo))) = q11EdgeS004G011082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (465947155762 : Int) * 549755813888 = (232973577881 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G011082P07LogY * q11EdgeS004G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G011082P07LogY) * q11EdgeS004G011082P07LogP6) / ((1 : Rat) - (q11EdgeS004G011082P07LogY ^ 2))))) + ((q11EdgeS004G011082P07LogUp - q11EdgeS004G011082P07LogDown) / q11EdgeS004G011082P07LogDown)) + ((q11EdgeS004G011082P07LogK : Rat) * L2.hi))) = q11EdgeS004G011082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G011082P07LogValue : QI := ⟨((116486788935 : Rat) / 274877906944), ((232973577881 : Rat) / 549755813888)⟩
theorem q11EdgeS004G011082P07LogValue_exact : logI q11EdgeS004G011082P07LogArgument = q11EdgeS004G011082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P07LogArgument q11EdgeS004G011082P07LogK q11EdgeS004G011082P07LogPositive q11EdgeS004G011082P07LogValue q11EdgeS004G011082P07LogK_exact q11EdgeS004G011082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P07LogArgument = N3.frac (731174074394435557724545060849659918280729) (478604746936898367166344775615720031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (478604746936898367166344775615720031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478604746936898367166344775615720031640624 rfl
  have hInt7 : (0 : Int) * 478604746936898367166344775615720031640625 < (731174074394435557724545060849659918280729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731174074394435557724545060849659918280728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P07LogPositive.lo = N3.frac (116486788935) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G011082P07LogPositive.hi = N3.frac (232973577881) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G011082P07LogValue.lo = N3.frac (116486788935) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G011082P07LogValue.hi = N3.frac (232973577881) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (116486788935 : Int) * 274877906944 = (116486788935 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G011082P07LogPositive.lo = q11EdgeS004G011082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (232973577881 : Int) * 549755813888 = (232973577881 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G011082P07LogPositive.hi = q11EdgeS004G011082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P07AtanMagnitude : Rat := ((715675504815139273723 : Rat) / 467955816506250000000)
def q11EdgeS004G011082P07AtanReduced : Rat := ((467955816506250000000 : Rat) / 715675504815139273723)
def q11EdgeS004G011082P07AtanRatio : Rat := ((-275203248420417821169 : Rat) / 4266569468779307094892)
def q11EdgeS004G011082P07AtanDown : Rat := ((-2216279773 : Rat) / 34359738368)
def q11EdgeS004G011082P07AtanUp : Rat := ((-70920952735 : Rat) / 1099511627776)
def q11EdgeS004G011082P07AtanIndex : Nat := 3
theorem q11EdgeS004G011082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P07AtanArgument = q11EdgeS004G011082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P07AtanArgument = N3.frac (715675504815139273723) (467955816506250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (467955816506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467955816506249999999 rfl
  have hInt5 : (0 : Int) * 467955816506250000000 ≤ (715675504815139273723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 715675504815139273723 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P07AtanMagnitude = N3.frac (715675504815139273723) (467955816506250000000) := rfl
  have hInt8 : (467955816506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (467955816506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (715675504815139273723 : Int) * 467955816506250000000 = (715675504815139273723 : Int) * 467955816506250000000 := rfl
  have hBridge11 : q11EdgeS004G011082P07AtanArgument = q11EdgeS004G011082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P07AtanMagnitude = q11EdgeS004G011082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P07AtanMagnitude = N3.frac (715675504815139273723) (467955816506250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (467955816506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467955816506249999999 rfl
  have hInt5 : (1 : Int) * 467955816506250000000 < (715675504815139273723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247719688308889273722 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (467955816506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 467955816506250000000 * (715675504815139273723 : Int) = (467955816506250000000 : Int) * 1 * (715675504815139273723 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P07AtanMagnitude) = N3.frac (467955816506250000000) (715675504815139273723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P07AtanReduced = N3.frac (467955816506250000000) (715675504815139273723) := rfl
  have hInt14 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (467955816506250000000 : Int) * 715675504815139273723 = (467955816506250000000 : Int) * 715675504815139273723 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P07AtanMagnitude) = q11EdgeS004G011082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P07AtanIndex_exact : atIdx q11EdgeS004G011082P07AtanReduced = q11EdgeS004G011082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P07AtanReduced = N3.frac (467955816506250000000) (715675504815139273723) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (715675504815139273723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715675504815139273722 rfl
  have hInt12 : (1 : Int) * 715675504815139273723 ≤ (467955816506250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3027971027234860726277 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (715675504815139273723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715675504815139273722 rfl
  have hInt24 : (3 : Int) * 715675504815139273723 ≤ (467955816506250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1596620017604582178831 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (715675504815139273723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715675504815139273722 rfl
  have hInt36 : (5 : Int) * 715675504815139273723 ≤ (467955816506250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165269007974303631385 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G011082P07AtanIndex]
theorem q11EdgeS004G011082P07AtanRatio_exact : (q11EdgeS004G011082P07AtanReduced - (q11EdgeS004G011082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P07AtanReduced * ((q11EdgeS004G011082P07AtanIndex : Rat) / 4)) = q11EdgeS004G011082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P07AtanReduced = N3.frac (467955816506250000000) (715675504815139273723) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G011082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G011082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G011082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2862702019260557094892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((467955816506250000000 : Int) * 4 - (3 : Int) * 715675504815139273723) * (2862702019260557094892 : Int) = (-275203248420417821169 : Int) * 715675504815139273723 * 4 := rfl
  have hBridge16 : (q11EdgeS004G011082P07AtanReduced - ((q11EdgeS004G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-275203248420417821169) (2862702019260557094892) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (467955816506250000000 : Int) * (3 : Int) * (715675504815139273723 : Int) = (350966862379687500000 : Int) * 715675504815139273723 * 4 := rfl
  have hBridge22 : (q11EdgeS004G011082P07AtanReduced * ((q11EdgeS004G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (350966862379687500000) (715675504815139273723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 715675504815139273723 + (350966862379687500000 : Int) * 1) * (715675504815139273723 : Int) = (1066642367194826773723 : Int) * 1 * 715675504815139273723 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P07AtanReduced * ((q11EdgeS004G011082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1066642367194826773723) (715675504815139273723) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2862702019260557094892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (715675504815139273723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4266569468779307094892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1066642367194826773723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-275203248420417821169 : Int) * 715675504815139273723 * (4266569468779307094892 : Int) = (-275203248420417821169 : Int) * 2862702019260557094892 * (1066642367194826773723 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P07AtanReduced - ((q11EdgeS004G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P07AtanReduced * ((q11EdgeS004G011082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-275203248420417821169) (4266569468779307094892) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P07AtanRatio = N3.frac (-275203248420417821169) (4266569468779307094892) := rfl
  have hInt35 : (4266569468779307094892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4266569468779307094892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-275203248420417821169 : Int) * 4266569468779307094892 = (-275203248420417821169 : Int) * 4266569468779307094892 := rfl
  have hBridge38 : ((q11EdgeS004G011082P07AtanReduced - ((q11EdgeS004G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P07AtanReduced * ((q11EdgeS004G011082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P07AtanDown_exact : rdn q11EdgeS004G011082P07AtanRatio = q11EdgeS004G011082P07AtanDown := by
  have hBridge1 : q11EdgeS004G011082P07AtanRatio = N3.frac (-275203248420417821169) (4266569468779307094892) := rfl
  have hInt2 : 0 < (4266569468779307094892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-70920952736 : Int) * 4266569468779307094892 ≤ (-275203248420417821169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181366744098537834368 rfl
  have hInt4 : (-275203248420417821169 : Int) * 1099511627776 < ((-70920952736 : Int)+1) * 4266569468779307094892 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4085202724680769260523 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P07AtanRatio) = N3.frac (-70920952736) 1099511627776 := root129_rdn_cert (-70920952736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70920952736 : Int) * 34359738368 = (-2216279773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P07AtanRatio) = q11EdgeS004G011082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P07AtanUp_exact : rup q11EdgeS004G011082P07AtanRatio = q11EdgeS004G011082P07AtanUp := by
  have hBridge1 : q11EdgeS004G011082P07AtanRatio = N3.frac (-275203248420417821169) (4266569468779307094892) := rfl
  have hInt2 : 0 < (4266569468779307094892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-70920952735 : Int)-1) * 4266569468779307094892 < (-275203248420417821169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181366744098537834367 rfl
  have hInt4 : (-275203248420417821169 : Int) * 1099511627776 ≤ (-70920952735 : Int) * 4266569468779307094892 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4085202724680769260524 rfl
  have hBridge5 : (rup q11EdgeS004G011082P07AtanRatio) = N3.frac (-70920952735) 1099511627776 := root129_rup_cert (-70920952735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P07AtanUp = N3.frac (-70920952735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-70920952735 : Int) * 1099511627776 = (-70920952735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P07AtanRatio) = q11EdgeS004G011082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P07AtanH0 : Rat := ((7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS004G011082P07AtanH1 : Rat := ((2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS004G011082P07AtanH2 : Rat := ((1136956726145452539596939076599474024398940194091953830895716688957 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS004G011082P07AtanH3 : Rat := ((137540862265529503910680066142594046903100015 : Rat) / (693 * 2 ^ 140))
def q11EdgeS004G011082P07AtanH4 : Rat := ((12942300763601643953903 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G011082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P07AtanP1 : Rat := ((4911896032208931529 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G011082P07AtanP2 : Rat := ((24126722631229844920553238239810277841 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G011082P07AtanP3 : Rat := ((118507953162543307594342560804558839751370256931234948889 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G011082P07AtanP4 : Rat := ((582098744924298371453717248849034595463951380143073209933367674177615621281 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G011082P07AtanP5 : Rat := ((2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G011082P07AtanP6 : Rat := ((14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G011082P07AtanH6_exact : hsum (-q11EdgeS004G011082P07AtanDown ^ 2) 6 0 = q11EdgeS004G011082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge8 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (-4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P07AtanH5_exact : hsum (-q11EdgeS004G011082P07AtanDown ^ 2) 5 1 = q11EdgeS004G011082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge8 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (-4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4911896032208931529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH6)) = q11EdgeS004G011082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P07AtanDown ^ 2) 5 0 q11EdgeS004G011082P07AtanH6 q11EdgeS004G011082P07AtanH5 q11EdgeS004G011082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8ec1505369bcc7ab : q11EdgeS004G011082P07AtanH4 = N3.frac (12942300763601643953903) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanH4_exact : hsum (-q11EdgeS004G011082P07AtanDown ^ 2) 4 2 = q11EdgeS004G011082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge8 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (-4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P07AtanH4 = N3.frac (12942300763601643953903) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_8ec1505369bcc7ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4911896032208931529 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-4911896032208931529 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH5) = N3.frac (-4911896032208931529) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-4911896032208931529 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12942300763601643953903 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH5)) = N3.frac (12942300763601643953903) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12942300763601643953903 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12942300763601643953903 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH5)) = q11EdgeS004G011082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P07AtanDown ^ 2) 4 1 q11EdgeS004G011082P07AtanH5 q11EdgeS004G011082P07AtanH4 q11EdgeS004G011082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_981b7b39c75de599 : q11EdgeS004G011082P07AtanH3 = N3.frac (137540862265529503910680066142594046903100015) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanH3_exact : hsum (-q11EdgeS004G011082P07AtanDown ^ 2) 3 3 = q11EdgeS004G011082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge8 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (-4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P07AtanH3 = N3.frac (137540862265529503910680066142594046903100015) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_981b7b39c75de599
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P07AtanH4 = N3.frac (12942300763601643953903) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_8ec1505369bcc7ab
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4911896032208931529 : Int) * (12942300763601643953903 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-63571235768389539653170095631098559307687 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH4) = N3.frac (-63571235768389539653170095631098559307687) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-63571235768389539653170095631098559307687 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137540862265529503910680066142594046903100015 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH4)) = N3.frac (137540862265529503910680066142594046903100015) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137540862265529503910680066142594046903100015 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137540862265529503910680066142594046903100015 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH4)) = q11EdgeS004G011082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P07AtanDown ^ 2) 3 2 q11EdgeS004G011082P07AtanH4 q11EdgeS004G011082P07AtanH3 q11EdgeS004G011082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a726d719d0c576d2 : q11EdgeS004G011082P07AtanH2 = N3.frac (1136956726145452539596939076599474024398940194091953830895716688957) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanH2_exact : hsum (-q11EdgeS004G011082P07AtanDown ^ 2) 2 4 = q11EdgeS004G011082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge8 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (-4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P07AtanH2 = N3.frac (1136956726145452539596939076599474024398940194091953830895716688957) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a726d719d0c576d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P07AtanH3 = N3.frac (137540862265529503910680066142594046903100015) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_981b7b39c75de599
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4911896032208931529 : Int) * (137540862265529503910680066142594046903100015 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-675586415628649523290913382553975110819152158423402880973872935 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH3) = N3.frac (-675586415628649523290913382553975110819152158423402880973872935) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-675586415628649523290913382553975110819152158423402880973872935 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1136956726145452539596939076599474024398940194091953830895716688957 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH3)) = N3.frac (1136956726145452539596939076599474024398940194091953830895716688957) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1136956726145452539596939076599474024398940194091953830895716688957 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1136956726145452539596939076599474024398940194091953830895716688957 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH3)) = q11EdgeS004G011082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P07AtanDown ^ 2) 2 3 q11EdgeS004G011082P07AtanH3 q11EdgeS004G011082P07AtanH2 q11EdgeS004G011082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d31e4c068e4a977 : q11EdgeS004G011082P07AtanH1 = N3.frac (2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanH1_exact : hsum (-q11EdgeS004G011082P07AtanDown ^ 2) 1 5 = q11EdgeS004G011082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge8 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (-4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P07AtanH1 = N3.frac (2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_8d31e4c068e4a977
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P07AtanH2 = N3.frac (1136956726145452539596939076599474024398940194091953830895716688957) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a726d719d0c576d2
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4911896032208931529 : Int) * (1136956726145452539596939076599474024398940194091953830895716688957 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-5584613231947105091290931605189622038726001752879031745835058490770516045998603425253 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH2) = N3.frac (-5584613231947105091290931605189622038726001752879031745835058490770516045998603425253) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-5584613231947105091290931605189622038726001752879031745835058490770516045998603425253 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH2)) = N3.frac (2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH2)) = q11EdgeS004G011082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P07AtanDown ^ 2) 1 4 q11EdgeS004G011082P07AtanH2 q11EdgeS004G011082P07AtanH1 q11EdgeS004G011082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8a59a48f3a6edf7a : q11EdgeS004G011082P07AtanH0 = N3.frac (7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanH0_exact : hsum (-q11EdgeS004G011082P07AtanDown ^ 2) 0 6 = q11EdgeS004G011082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge8 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (-4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P07AtanH0 = N3.frac (7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_8a59a48f3a6edf7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P07AtanH1 = N3.frac (2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_8d31e4c068e4a977
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4911896032208931529 : Int) * (2238197957288769971820687570775974715133253897352342115300008274757663933366017211968027 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-10993795665704844824167806499148012532188880283351634717567631024230060258447823177175770824905660980223283 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH1) = N3.frac (-10993795665704844824167806499148012532188880283351634717567631024230060258447823177175770824905660980223283) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-10993795665704844824167806499148012532188880283351634717567631024230060258447823177175770824905660980223283 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH1)) = N3.frac (7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P07AtanDown ^ 2)) * q11EdgeS004G011082P07AtanH1)) = q11EdgeS004G011082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P07AtanDown ^ 2) 0 5 q11EdgeS004G011082P07AtanH1 q11EdgeS004G011082P07AtanH0 q11EdgeS004G011082P07AtanH1_exact hBridge33
theorem q11EdgeS004G011082P07AtanP0_exact : (q11EdgeS004G011082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e4febf28e450fef : q11EdgeS004G011082P07AtanP1 = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanP1_exact : (q11EdgeS004G011082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P07AtanP1 = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3e4febf28e450fef
  have hBridge2 : q11EdgeS004G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge10 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4911896032208931529 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P07AtanP0 * (q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4911896032208931529 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (4911896032208931529 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P07AtanP0 * (q11EdgeS004G011082P07AtanDown ^ 2)) = q11EdgeS004G011082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07AtanDown ^ 2) 0 q11EdgeS004G011082P07AtanP0 q11EdgeS004G011082P07AtanP1 q11EdgeS004G011082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_880e8cc1574c2410 : q11EdgeS004G011082P07AtanP2 = N3.frac (24126722631229844920553238239810277841) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanP2_exact : (q11EdgeS004G011082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P07AtanP2 = N3.frac (24126722631229844920553238239810277841) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_880e8cc1574c2410
  have hBridge2 : q11EdgeS004G011082P07AtanP1 = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3e4febf28e450fef
  have hBridge3 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge10 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4911896032208931529 : Int) * (4911896032208931529 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (24126722631229844920553238239810277841 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P07AtanP1 * (q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (24126722631229844920553238239810277841) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24126722631229844920553238239810277841 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (24126722631229844920553238239810277841 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P07AtanP1 * (q11EdgeS004G011082P07AtanDown ^ 2)) = q11EdgeS004G011082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07AtanDown ^ 2) 1 q11EdgeS004G011082P07AtanP1 q11EdgeS004G011082P07AtanP2 q11EdgeS004G011082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb024bdca93a098d : q11EdgeS004G011082P07AtanP3 = N3.frac (118507953162543307594342560804558839751370256931234948889) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanP3_exact : (q11EdgeS004G011082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P07AtanP3 = N3.frac (118507953162543307594342560804558839751370256931234948889) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_bb024bdca93a098d
  have hBridge2 : q11EdgeS004G011082P07AtanP2 = N3.frac (24126722631229844920553238239810277841) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_880e8cc1574c2410
  have hBridge3 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge10 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24126722631229844920553238239810277841 : Int) * (4911896032208931529 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (118507953162543307594342560804558839751370256931234948889 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P07AtanP2 * (q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (118507953162543307594342560804558839751370256931234948889) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118507953162543307594342560804558839751370256931234948889 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (118507953162543307594342560804558839751370256931234948889 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P07AtanP2 * (q11EdgeS004G011082P07AtanDown ^ 2)) = q11EdgeS004G011082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07AtanDown ^ 2) 2 q11EdgeS004G011082P07AtanP2 q11EdgeS004G011082P07AtanP3 q11EdgeS004G011082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_60eac76052a22eb3 : q11EdgeS004G011082P07AtanP4 = N3.frac (582098744924298371453717248849034595463951380143073209933367674177615621281) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanP4_exact : (q11EdgeS004G011082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P07AtanP4 = N3.frac (582098744924298371453717248849034595463951380143073209933367674177615621281) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_60eac76052a22eb3
  have hBridge2 : q11EdgeS004G011082P07AtanP3 = N3.frac (118507953162543307594342560804558839751370256931234948889) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_bb024bdca93a098d
  have hBridge3 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge10 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118507953162543307594342560804558839751370256931234948889 : Int) * (4911896032208931529 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (582098744924298371453717248849034595463951380143073209933367674177615621281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P07AtanP3 * (q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (582098744924298371453717248849034595463951380143073209933367674177615621281) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (582098744924298371453717248849034595463951380143073209933367674177615621281 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (582098744924298371453717248849034595463951380143073209933367674177615621281 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P07AtanP3 * (q11EdgeS004G011082P07AtanDown ^ 2)) = q11EdgeS004G011082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07AtanDown ^ 2) 3 q11EdgeS004G011082P07AtanP3 q11EdgeS004G011082P07AtanP4 q11EdgeS004G011082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c62d52643370d6da : q11EdgeS004G011082P07AtanP5 = N3.frac (2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanP5_exact : (q11EdgeS004G011082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P07AtanP5 = N3.frac (2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c62d52643370d6da
  have hBridge2 : q11EdgeS004G011082P07AtanP4 = N3.frac (582098744924298371453717248849034595463951380143073209933367674177615621281) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_60eac76052a22eb3
  have hBridge3 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge10 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (582098744924298371453717248849034595463951380143073209933367674177615621281 : Int) * (4911896032208931529 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P07AtanP4 * (q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P07AtanP4 * (q11EdgeS004G011082P07AtanDown ^ 2)) = q11EdgeS004G011082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07AtanDown ^ 2) 4 q11EdgeS004G011082P07AtanP4 q11EdgeS004G011082P07AtanP5 q11EdgeS004G011082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e30a1946d9b850e : q11EdgeS004G011082P07AtanP6 = N3.frac (14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanP6_exact : (q11EdgeS004G011082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P07AtanP6 = N3.frac (14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_1e30a1946d9b850e
  have hBridge2 : q11EdgeS004G011082P07AtanP5 = N3.frac (2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c62d52643370d6da
  have hBridge3 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2216279773 : Int) * (-2216279773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4911896032208931529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P07AtanDown ^ 2) = (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanDown) := pow_two q11EdgeS004G011082P07AtanDown
  have hBridge10 : (q11EdgeS004G011082P07AtanDown ^ 2) = N3.frac (4911896032208931529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2859208515547460091933590474271564694025810271369864718392164187700415529676461706320524268649 : Int) * (4911896032208931529 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P07AtanP5 * (q11EdgeS004G011082P07AtanDown ^ 2)) = N3.frac (14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P07AtanP5 * (q11EdgeS004G011082P07AtanDown ^ 2)) = q11EdgeS004G011082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P07AtanDown ^ 2) 5 q11EdgeS004G011082P07AtanP5 q11EdgeS004G011082P07AtanP6 q11EdgeS004G011082P07AtanP5_exact hBridge19
def q11EdgeS004G011082P07AtanSeries : QI := ⟨((-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397 : Rat) / (45045 * 2 ^ 455)), ((-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS004G011082P07AtanShifted : QI := ⟨((231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987 : Rat) / (4295825958251953125 * 2 ^ 455)), ((231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS004G011082P07AtanPositive : QI := ⟨((396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987 : Rat) / (4295825958251953125 * 2 ^ 455)), ((396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS004G011082P07AtanValue : QI := ⟨((272598678919 : Rat) / 274877906944), ((545197357839 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f7b842a245f75d82 : q11EdgeS004G011082P07AtanSeries.lo = N3.frac (-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ac71723b8c9fe94 : q11EdgeS004G011082P07AtanSeries.hi = N3.frac (-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanSeries_exact : atser q11EdgeS004G011082P07AtanRatio = q11EdgeS004G011082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P07AtanRatio q11EdgeS004G011082P07AtanDown q11EdgeS004G011082P07AtanUp q11EdgeS004G011082P07AtanH0 q11EdgeS004G011082P07AtanP6 q11EdgeS004G011082P07AtanSeries
    q11EdgeS004G011082P07AtanDown_exact q11EdgeS004G011082P07AtanUp_exact q11EdgeS004G011082P07AtanH0_exact q11EdgeS004G011082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P07AtanDown = N3.frac (-2216279773) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G011082P07AtanUp = N3.frac (-70920952735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P07AtanH0 = N3.frac (7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_8a59a48f3a6edf7a
  have hBridge7 : q11EdgeS004G011082P07AtanP6 = N3.frac (14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_1e30a1946d9b850e
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-2216279773 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2216279772 rfl
  have hBridge11 : q11EdgeS004G011082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-2216279773 : Int) * (7935978908739892942907326595722583237327908807184742459033177697451457705388152036785438515701679842931548877 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-17588349534394837647550951747604909548198702857752101786169512866776379361816754472976319323284775938011008799655964921 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanH0) = N3.frac (-17588349534394837647550951747604909548198702857752101786169512866776379361816754472976319323284775938011008799655964921) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G011082P07AtanDown) = N3.frac (2216279773) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2216279773) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2216279773 : Int) * (14044134962775558340130109367161662335266064750271711420108479453595003530324281309626380494948221200298442334321 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (31125732247281577888011815578718222654706123879335490274479528478788698458121296797286897278155471328551219308962535989133 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G011082P07AtanDown) * q11EdgeS004G011082P07AtanP6) = N3.frac (31125732247281577888011815578718222654706123879335490274479528478788698458121296797286897278155471328551219308962535989133) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31125732247281577888011815578718222654706123879335490274479528478788698458121296797286897278155471328551219308962535989133 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (31125732247281577888011815578718222654706123879335490274479528478788698458121296797286897278155471328551219308962535989133 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G011082P07AtanDown) * q11EdgeS004G011082P07AtanP6) / (13 : Rat)) = N3.frac (31125732247281577888011815578718222654706123879335490274479528478788698458121296797286897278155471328551219308962535989133) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-17588349534394837647550951747604909548198702857752101786169512866776379361816754472976319323284775938011008799655964921 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (31125732247281577888011815578718222654706123879335490274479528478788698458121296797286897278155471328551219308962535989133 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanH0) - (((-q11EdgeS004G011082P07AtanDown) * q11EdgeS004G011082P07AtanP6) / (13 : Rat))) = N3.frac (-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-17588349534394837647550951747604909548198702857752101786169512866776379361816754472976319323284775938011008799655964921 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (31125732247281577888011815578718222654706123879335490274479528478788698458121296797286897278155471328551219308962535989133 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-269940555073221754361919288145762989515169485473889992513922739438693061384504684360527374879680807494064598732068541101020553902576203117707 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanH0) + (((-q11EdgeS004G011082P07AtanDown) * q11EdgeS004G011082P07AtanP6) / (13 : Rat))) = N3.frac (-269940555073221754361919288145762989515169485473889992513922739438693061384504684360527374879680807494064598732068541101020553902576203117707) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-70920952735 : Int) * 34359738368 - (-2216279773 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS004G011082P07AtanUp - q11EdgeS004G011082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-269940555073221754361919288145762989515169485473889992513922739438693061384504684360527374879680807494064598732068541101020553902576203117707 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanH0) + (((-q11EdgeS004G011082P07AtanDown) * q11EdgeS004G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P07AtanUp - q11EdgeS004G011082P07AtanDown)) = N3.frac (-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G011082P07AtanSeries.lo = N3.frac (-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f7b842a245f75d82
  have hBridge53 : q11EdgeS004G011082P07AtanSeries.hi = N3.frac (-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9ac71723b8c9fe94
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanH0) - (((-q11EdgeS004G011082P07AtanDown) * q11EdgeS004G011082P07AtanP6) / (13 : Rat))) = q11EdgeS004G011082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G011082P07AtanDown * q11EdgeS004G011082P07AtanH0) + (((-q11EdgeS004G011082P07AtanDown) * q11EdgeS004G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P07AtanUp - q11EdgeS004G011082P07AtanDown)) = q11EdgeS004G011082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d38bfa95376a2502 : q11EdgeS004G011082P07AtanShifted.lo = N3.frac (231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8092aa602d04407e : q11EdgeS004G011082P07AtanShifted.hi = N3.frac (231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanShifted_exact : atanS q11EdgeS004G011082P07AtanReduced = q11EdgeS004G011082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P07AtanReduced q11EdgeS004G011082P07AtanRatio q11EdgeS004G011082P07AtanIndex q11EdgeS004G011082P07AtanSeries q11EdgeS004G011082P07AtanShifted
    q11EdgeS004G011082P07AtanIndex_exact q11EdgeS004G011082P07AtanRatio_exact q11EdgeS004G011082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P07AtanSeries.lo = N3.frac (-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f7b842a245f75d82
  have hBridge9 : q11EdgeS004G011082P07AtanSeries.hi = N3.frac (-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9ac71723b8c9fe94
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-269940555073221970063243761807097753437051445991172989627361223233640663527637042366207689660267612692262736349484847960970365012950607809397 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G011082P07AtanSeries.lo) = N3.frac (231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-269940555069410264299307224383869994308726455523288969929074605355790404746663326425648700374375764552079705931305693594375155224199856043147 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G011082P07AtanSeries.hi) = N3.frac (231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P07AtanShifted.lo = N3.frac (231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d38bfa95376a2502
  have hBridge21 : q11EdgeS004G011082P07AtanShifted.hi = N3.frac (231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8092aa602d04407e
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G011082P07AtanSeries.lo) = q11EdgeS004G011082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G011082P07AtanSeries.hi) = q11EdgeS004G011082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bf8a3e1f9ca6c8e1 : q11EdgeS004G011082P07AtanPositive.lo = N3.frac (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ac2fe716f2f6223 : q11EdgeS004G011082P07AtanPositive.hi = N3.frac (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P07AtanPositive_exact : atanP q11EdgeS004G011082P07AtanMagnitude = q11EdgeS004G011082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P07AtanMagnitude q11EdgeS004G011082P07AtanReduced q11EdgeS004G011082P07AtanShifted q11EdgeS004G011082P07AtanPositive
    q11EdgeS004G011082P07AtanReduced_exact q11EdgeS004G011082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P07AtanMagnitude = N3.frac (715675504815139273723) (467955816506250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (467955816506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467955816506249999999 rfl
  have hInt7 : (1 : Int) * 467955816506250000000 < (715675504815139273723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247719688308889273722 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P07AtanShifted.lo = N3.frac (231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d38bfa95376a2502
  have hBridge24 : q11EdgeS004G011082P07AtanShifted.hi = N3.frac (231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8092aa602d04407e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (231440496912359852544925990272813498294571419943967167733267246940062038685679319066699797510126578059484039627602089877456855512182501989015991394333441893 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P07AtanShifted.hi) = N3.frac (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (231440496911996339955649932546313712154741912144203263092851915186364951420643468458695537249761611347430716861227259270770947012910413266373850389324152987 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P07AtanShifted.lo) = N3.frac (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P07AtanPositive.lo = N3.frac (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bf8a3e1f9ca6c8e1
  have hBridge46 : q11EdgeS004G011082P07AtanPositive.hi = N3.frac (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7ac2fe716f2f6223
  have hInt47 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P07AtanShifted.hi) = q11EdgeS004G011082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P07AtanShifted.lo) = q11EdgeS004G011082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P07AtanValue_exact : atanI q11EdgeS004G011082P07AtanArgument = q11EdgeS004G011082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P07AtanArgument q11EdgeS004G011082P07AtanMagnitude q11EdgeS004G011082P07AtanPositive q11EdgeS004G011082P07AtanValue
    q11EdgeS004G011082P07AtanMagnitude_exact q11EdgeS004G011082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P07AtanArgument = N3.frac (715675504815139273723) (467955816506250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (467955816506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467955816506249999999 rfl
  have hInt7 : (0 : Int) * 467955816506250000000 ≤ (715675504815139273723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 715675504815139273723 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P07AtanPositive.lo = N3.frac (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bf8a3e1f9ca6c8e1
  have hBridge10 : q11EdgeS004G011082P07AtanPositive.hi = N3.frac (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7ac2fe716f2f6223
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1090394715676 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 275297616030706170683469064251446140898317467358013518587641320882510954135941112544687304622516822097138174554828373524447130318847768580200678268875046912 rfl
  have hInt13 : (396349775612488379115548993268379085180237533502404944827604462700824903387308192743244978260134539240985378148355847014748898225656295712743088392544632987 : Int) * 1099511627776 < ((1090394715676 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124366084358644566435601869907674516449824318434958185823732287785603019656392987262786766170958273248132184157992182933268520686534887419799321731124953087 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P07AtanPositive.lo) = N3.frac (1090394715676) 1099511627776 := root129_rdn_cert (1090394715676 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1090394715678 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 275320236590516614742692769340026889335993120025955739521181985312177595320956599715352708591582639863411484769471764118462832624303376289079568486784565247 rfl
  have hInt17 : (396349775612851891706823369496825625005662395972964452754760503383486849174400911394589808389461176452076071268698053098161158518492487217673807652580835173 : Int) * 1099511627776 ≤ (1090394715678 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124343463798834122376378164819093768012148665767015964890191623355936378471377500092121362201892455481858873943348792339252818381079279710920431513215434752 rfl
  have hBridge18 : (rup q11EdgeS004G011082P07AtanPositive.hi) = N3.frac (1090394715678) 1099511627776 := root129_rup_cert (1090394715678 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P07AtanValue.lo = N3.frac (272598678919) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G011082P07AtanValue.hi = N3.frac (545197357839) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1090394715676 : Int) * 274877906944 = (272598678919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P07AtanPositive.lo) = q11EdgeS004G011082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1090394715678 : Int) * 549755813888 = (545197357839 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P07AtanPositive.hi) = q11EdgeS004G011082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P07 : EV := ⟨⟨((-79431552989 : Rat) / 549755813888), ((-39715776491 : Rat) / 274877906944)⟩, ⟨((116486788935 : Rat) / 549755813888), ((232973577881 : Rat) / 1099511627776)⟩, ⟨((272598678919 : Rat) / 274877906944), ((545197357839 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G011082P07AtU_exact : edge q11EdgeS004G011082P07U q11EdgeS004G011082Y = q11EdgeS004G011082P07 := by
  refine q11Edge082_exact q11EdgeS004G011082P07U q11EdgeS004G011082Y q11EdgeS004G011082P07LogArgument q11EdgeS004G011082P07AtanArgument q11EdgeS004G011082P07LogValue q11EdgeS004G011082P07AtanValue q11EdgeS004G011082P07
    q11EdgeS004G011082P07LogArgument_exact q11EdgeS004G011082P07AtanArgument_exact q11EdgeS004G011082P07LogValue_exact q11EdgeS004G011082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P07U = N3.frac (715675504815139273723) (691812653062155525625) := rfl
  have hBridge5 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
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
  have hInt17 : 0 < (691812653062155525625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 691812653062155525624 rfl
  have hInt18 : (0 : Int) * 691812653062155525625 ≤ (715675504815139273723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 715675504815139273723 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P07LogValue.lo = N3.frac (116486788935) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G011082P07LogValue.hi = N3.frac (232973577881) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (116486788935 : Int) * (549755813888 : Int) = (116486788935 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.lo) = N3.frac (116486788935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (232973577881 : Int) * (1099511627776 : Int) = (232973577881 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.hi) = N3.frac (232973577881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P07AtanValue.lo = N3.frac (272598678919) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G011082P07AtanValue.hi = N3.frac (545197357839) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((116486788935 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-433269024953 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.lo) - (1 : Rat)) = N3.frac (-433269024953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (691812653062155525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (380328028142201886441608314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (715675504815139273723 : Int) * (-433269024953 : Int) * (380328028142201886441608314880000 : Int) = (-310080028154001449638860784210019 : Int) * 691812653062155525625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.lo) - (1 : Rat))) = N3.frac (-310080028154001449638860784210019) (380328028142201886441608314880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2377050175888761790260051968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (272598678919 : Int) * (2377050175888761790260051968 : Int) = (1594551717150821551334296875 : Int) * 1106900244899448841 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P07AtanValue.lo) = N3.frac (1594551717150821551334296875) (2377050175888761790260051968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (380328028142201886441608314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2377050175888761790260051968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (380328028142201886441608314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-310080028154001449638860784210019 : Int) * 2377050175888761790260051968 + (1594551717150821551334296875 : Int) * 380328028142201886441608314880000) * (380328028142201886441608314880000 : Int) = (-54951753409870001425373284210019 : Int) * 380328028142201886441608314880000 * 2377050175888761790260051968 := rfl
  have hBridge57 : ((q11EdgeS004G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P07AtanValue.lo)) = N3.frac (-54951753409870001425373284210019) (380328028142201886441608314880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((232973577881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-866538049895 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.hi) - (1 : Rat)) = N3.frac (-866538049895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (691812653062155525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (152131211256880754576643325952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (715675504815139273723 : Int) * (-866538049895 : Int) * (152131211256880754576643325952000 : Int) = (-124032011260026093744951007281817 : Int) * 691812653062155525625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.hi) - (1 : Rat))) = N3.frac (-124032011260026093744951007281817) (152131211256880754576643325952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (545197357839 : Int) * (4754100351777523580520103936 : Int) = (3189103434307492550374921875 : Int) * 1106900244899448841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P07AtanValue.hi) = N3.frac (3189103434307492550374921875) (4754100351777523580520103936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (152131211256880754576643325952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4754100351777523580520103936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (152131211256880754576643325952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-124032011260026093744951007281817 : Int) * 4754100351777523580520103936 + (3189103434307492550374921875 : Int) * 152131211256880754576643325952000) * (152131211256880754576643325952000 : Int) = (-21980701362186332132953507281817 : Int) * 152131211256880754576643325952000 * 4754100351777523580520103936 := rfl
  have hBridge77 : ((q11EdgeS004G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P07AtanValue.hi)) = N3.frac (-21980701362186332132953507281817) (152131211256880754576643325952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (380328028142201886441608314880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-158863105978 : Int) * 380328028142201886441608314880000 ≤ (-54951753409870001425373284210019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326860968281123125366365414752256 rfl
  have hInt80 : (-54951753409870001425373284210019 : Int) * 1099511627776 < ((-158863105978 : Int)+1) * 380328028142201886441608314880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53467059861078761075242900127743 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P07AtanValue.lo))) = N3.frac (-158863105978) 1099511627776 := root129_rdn_cert (-158863105978 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (152131211256880754576643325952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-158863105964 : Int)-1) * 152131211256880754576643325952000 < (-21980701362186332132953507281817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90013571955762562763731666731007 rfl
  have hInt84 : (-21980701362186332132953507281817 : Int) * 1099511627776 ≤ (-158863105964 : Int) * 152131211256880754576643325952000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62117639301118191812911659220992 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P07AtanValue.hi))) = N3.frac (-158863105964) 1099511627776 := root129_rup_cert (-158863105964 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P07.g.lo = N3.frac (-79431552989) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-158863105978 : Int) * 549755813888 = (-79431552989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P07AtanValue.lo))) = q11EdgeS004G011082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P07.g.hi = N3.frac (-39715776491) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-158863105964 : Int) * 274877906944 = (-39715776491 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P07AtanValue.hi))) = q11EdgeS004G011082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P07.l.lo = N3.frac (116486788935) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116486788935 : Int) * 549755813888 = (116486788935 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.lo) = q11EdgeS004G011082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P07.l.hi = N3.frac (232973577881) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (232973577881 : Int) * 1099511627776 = (232973577881 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P07LogValue.hi) = q11EdgeS004G011082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P07.a.lo = N3.frac (272598678919) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (272598678919 : Int) * 274877906944 = (272598678919 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G011082P07AtanValue.lo = q11EdgeS004G011082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P07.a.hi = N3.frac (545197357839) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (545197357839 : Int) * 549755813888 = (545197357839 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G011082P07AtanValue.hi = q11EdgeS004G011082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P07_exact : edge (q11EdgeS004G011082X - pinnedEdge 7) q11EdgeS004G011082Y = q11EdgeS004G011082P07 := by
  rw [q11EdgeS004G011082P07U_exact]
  exact q11EdgeS004G011082P07AtU_exact

end Li2Lean.P0.Q11Data
end
