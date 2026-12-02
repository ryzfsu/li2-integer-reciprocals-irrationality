/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082P03U : Rat := ((2226379238408503670031 : Rat) / 1250478278626801251250)
def q11EdgeS000G025082P03LogArgument : Rat := ((4959899689399939375474673931184796127540961 : Rat) / 1563695925317447983015570503568565626562500)
def q11EdgeS000G025082P03AtanArgument : Rat := ((2226379238408503670031 : Rat) / 55992644012500000000)
theorem q11EdgeS000G025082P03U_exact : q11EdgeS000G025082X - pinnedEdge 3 = q11EdgeS000G025082P03U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250478278626801251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (20 : Int) * 5001913114507205005000) * (1250478278626801251250 : Int) = (2226379238408503670031 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 3) = N3.frac (2226379238408503670031) (1250478278626801251250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P03U = N3.frac (2226379238408503670031) (1250478278626801251250) := rfl
  have hInt9 : (1250478278626801251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250478278626801251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226379238408503670031 : Int) * 1250478278626801251250 = (2226379238408503670031 : Int) * 1250478278626801251250 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 3) = q11EdgeS000G025082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P03LogArgument_exact : q11EdgeS000G025082P03U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P03LogArgument := by
  have hBridge1 : q11EdgeS000G025082P03U = N3.frac (2226379238408503670031) (1250478278626801251250) := rfl
  have hInt2 : (1250478278626801251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250478278626801251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563695925317447983015570503568565626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226379238408503670031 : Int) * (2226379238408503670031 : Int) * (1563695925317447983015570503568565626562500 : Int) = (4956764513216428823374517681184796127540961 : Int) * 1250478278626801251250 * 1250478278626801251250 := rfl
  have hBridge6 : (q11EdgeS000G025082P03U * q11EdgeS000G025082P03U) = N3.frac (4956764513216428823374517681184796127540961) (1563695925317447983015570503568565626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03U ^ 2) = (q11EdgeS000G025082P03U * q11EdgeS000G025082P03U) := pow_two q11EdgeS000G025082P03U
  have hBridge8 : (q11EdgeS000G025082P03U ^ 2) = N3.frac (4956764513216428823374517681184796127540961) (1563695925317447983015570503568565626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (1563695925317447983015570503568565626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563695925317447983015570503568565626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4956764513216428823374517681184796127540961 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 1563695925317447983015570503568565626562500) * (1563695925317447983015570503568565626562500 : Int) = (4959899689399939375474673931184796127540961 : Int) * 1563695925317447983015570503568565626562500 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P03U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (4959899689399939375474673931184796127540961) (1563695925317447983015570503568565626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P03LogArgument = N3.frac (4959899689399939375474673931184796127540961) (1563695925317447983015570503568565626562500) := rfl
  have hInt23 : (1563695925317447983015570503568565626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563695925317447983015570503568565626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4959899689399939375474673931184796127540961 : Int) * 1563695925317447983015570503568565626562500 = (4959899689399939375474673931184796127540961 : Int) * 1563695925317447983015570503568565626562500 := rfl
  have hBridge26 : ((q11EdgeS000G025082P03U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P03AtanArgument_exact : q11EdgeS000G025082P03U / q11EdgeS000G025082Y = q11EdgeS000G025082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P03U = N3.frac (2226379238408503670031) (1250478278626801251250) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (1250478278626801251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55992644012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226379238408503670031 : Int) * 1000382622901441001 * (55992644012500000000 : Int) = (2226379238408503670031 : Int) * 1250478278626801251250 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P03U / q11EdgeS000G025082Y) = N3.frac (2226379238408503670031) (55992644012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P03AtanArgument = N3.frac (2226379238408503670031) (55992644012500000000) := rfl
  have hInt10 : (55992644012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55992644012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226379238408503670031 : Int) * 55992644012500000000 = (2226379238408503670031 : Int) * 55992644012500000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P03U / q11EdgeS000G025082Y) = q11EdgeS000G025082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P03LogK : Int := 2
def q11EdgeS000G025082P03LogDown : Rat := ((871887445123 : Rat) / 1099511627776)
def q11EdgeS000G025082P03LogUp : Rat := ((217971861281 : Rat) / 274877906944)
def q11EdgeS000G025082P03LogY : Rat := ((-227624182653 : Rat) / 1971399072899)
theorem q11EdgeS000G025082P03LogK_exact : logRed q11EdgeS000G025082P03LogArgument = q11EdgeS000G025082P03LogK := by
  have hBridge1 : q11EdgeS000G025082P03LogArgument = N3.frac (4959899689399939375474673931184796127540961) (1563695925317447983015570503568565626562500) := rfl
  have hInt2 : (1563695925317447983015570503568565626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-136830398233287314193031514339813381595359 : Int) * 4959899689399939375474673931184796127540961 + (434013441302518628476890678309776329917312 : Int) * 1563695925317447983015570503568565626562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P03LogArgument.num = (4959899689399939375474673931184796127540961 : Int) ∧ q11EdgeS000G025082P03LogArgument.den = (1563695925317447983015570503568565626562500 : Nat) := N3.canonical hInt2 (-136830398233287314193031514339813381595359) (434013441302518628476890678309776329917312) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4959899689399939375474673931184796127540961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4959899689399939375474673931184796127540961 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4959899689399939375474673931184796127540961 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563695925317447983015570503568565626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563695925317447983015570503568565626562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563695925317447983015570503568565626562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563695925317447983015570503568565626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3127391850634895966031141007137131253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4959899689399939375474673931184796127540961 : Int) * 1 * (3127391850634895966031141007137131253125000 : Int) = (4959899689399939375474673931184796127540961 : Int) * 1563695925317447983015570503568565626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P03LogArgument / pow2z (1 : Int)) = N3.frac (4959899689399939375474673931184796127540961) (3127391850634895966031141007137131253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3127391850634895966031141007137131253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127391850634895966031141007137131253124999 rfl
  have hInt41 : (4 : Int) * 3127391850634895966031141007137131253125000 < (4959899689399939375474673931184796127540961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2370131665660234262299457765005863370122882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G025082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4959899689399939375474673931184796127540961 : Int) - (Nat.log2 1563695925317447983015570503568565626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G025082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G025082P03LogDown_exact : rdn (q11EdgeS000G025082P03LogArgument / pow2z q11EdgeS000G025082P03LogK) = q11EdgeS000G025082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogArgument = N3.frac (4959899689399939375474673931184796127540961) (1563695925317447983015570503568565626562500) := rfl
  have hInt10 : (1563695925317447983015570503568565626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959899689399939375474673931184796127540961 : Int) * 1 * (6254783701269791932062282014274262506250000 : Int) = (4959899689399939375474673931184796127540961 : Int) * 1563695925317447983015570503568565626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P03LogArgument / pow2z q11EdgeS000G025082P03LogK) = N3.frac (4959899689399939375474673931184796127540961) (6254783701269791932062282014274262506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254783701269791932062282014274262506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871887445123 : Int) * 6254783701269791932062282014274262506250000 ≤ (4959899689399939375474673931184796127540961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703616820294532801127244865920013706582736 rfl
  have hInt18 : (4959899689399939375474673931184796127540961 : Int) * 1099511627776 < ((871887445123 : Int)+1) * 6254783701269791932062282014274262506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5551166880975259130935037148354248799667263 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P03LogArgument / pow2z q11EdgeS000G025082P03LogK)) = N3.frac (871887445123) 1099511627776 := root129_rdn_cert (871887445123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P03LogDown = N3.frac (871887445123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871887445123 : Int) * 1099511627776 = (871887445123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P03LogArgument / pow2z q11EdgeS000G025082P03LogK)) = q11EdgeS000G025082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P03LogUp_exact : rup (q11EdgeS000G025082P03LogArgument / pow2z q11EdgeS000G025082P03LogK) = q11EdgeS000G025082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogArgument = N3.frac (4959899689399939375474673931184796127540961) (1563695925317447983015570503568565626562500) := rfl
  have hInt10 : (1563695925317447983015570503568565626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959899689399939375474673931184796127540961 : Int) * 1 * (6254783701269791932062282014274262506250000 : Int) = (4959899689399939375474673931184796127540961 : Int) * 1563695925317447983015570503568565626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P03LogArgument / pow2z q11EdgeS000G025082P03LogK) = N3.frac (4959899689399939375474673931184796127540961) (6254783701269791932062282014274262506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6254783701269791932062282014274262506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871887445124 : Int)-1) * 6254783701269791932062282014274262506250000 < (4959899689399939375474673931184796127540961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703616820294532801127244865920013706582735 rfl
  have hInt18 : (4959899689399939375474673931184796127540961 : Int) * 1099511627776 ≤ (871887445124 : Int) * 6254783701269791932062282014274262506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5551166880975259130935037148354248799667264 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P03LogArgument / pow2z q11EdgeS000G025082P03LogK)) = N3.frac (871887445124) 1099511627776 := root129_rup_cert (871887445124 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P03LogUp = N3.frac (217971861281) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871887445124 : Int) * 274877906944 = (217971861281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P03LogArgument / pow2z q11EdgeS000G025082P03LogK)) = q11EdgeS000G025082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P03LogY_exact : logCoordinate q11EdgeS000G025082P03LogDown = q11EdgeS000G025082P03LogY := by
  have hBridge1 : q11EdgeS000G025082P03LogDown = N3.frac (871887445123) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871887445123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227624182653 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P03LogDown - (1 : Rat)) = N3.frac (-227624182653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871887445123 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971399072899 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P03LogDown + (1 : Rat)) = N3.frac (1971399072899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227624182653 : Int) * 1099511627776 * (1971399072899 : Int) = (-227624182653 : Int) * 1099511627776 * (1971399072899 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P03LogDown - (1 : Rat)) / (q11EdgeS000G025082P03LogDown + (1 : Rat))) = N3.frac (-227624182653) (1971399072899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P03LogDown = ((q11EdgeS000G025082P03LogDown - (1 : Rat)) / (q11EdgeS000G025082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P03LogDown = N3.frac (-227624182653) (1971399072899) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt23 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227624182653 : Int) * 1971399072899 = (-227624182653 : Int) * 1971399072899 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P03LogDown = q11EdgeS000G025082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P03LogH0 : Rat := ((48983451322824259256739995205291371755594345831742835394255897466678903724818009804790318969137844728026987169141992150214836 : Rat) / 48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055)
def q11EdgeS000G025082P03LogH1 : Rat := ((12648888433368479521220337031135133931687022745824064427428920481758203548364723938455143870945444727 : Rat) / 37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165)
def q11EdgeS000G025082P03LogH2 : Rat := ((651927044606513863543757797446164632917909686428293426671337287169424197536 : Rat) / 3228568293208184549324780701787984609731815781030343053328084470982294193055)
def q11EdgeS000G025082P03LogH3 : Rat := ((167887966574338575626420480118151576801159810110055 : Rat) / 1163024643335143307398521030620631208537577830966877)
def q11EdgeS000G025082P03LogH4 : Rat := ((43216872267653420633971892 : Rat) / 384755016158076634910155899)
def q11EdgeS000G025082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P03LogP1 : Rat := ((51812768528446306118409 : Rat) / 3886414304627036716264201)
def q11EdgeS000G025082P03LogP2 : Rat := ((2684562982582355997995710542415233308328691281 : Rat) / 15104216147209653342837935462605600110877634168401)
def q11EdgeS000G025082P03LogP3 : Rat := ((139094640416575043905425001451685474421567398617377110064749991891929 : Rat) / 58701241694694264533177830941599720176942105109642600969601535836041712601)
def q11EdgeS000G025082P03LogP4 : Rat := ((7206878407451475033469039942311732446159901249753084842461171633455958603948813054205420961 : Rat) / 228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801)
def q11EdgeS000G025082P03LogP5 : Rat := ((373408322737941020229177722749593407030079116519100270200906079037645742606775944544470774509037524950829756571049 : Rat) / 886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001)
def q11EdgeS000G025082P03LogP6 : Rat := ((19347318992616311703553336452650104561610562205905455613943614402148041342479612772609683122929241515397637199201678140384871240815341041 : Rat) / 3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201)
theorem q11EdgeS000G025082P03LogH6_exact : hsum (q11EdgeS000G025082P03LogY ^ 2) 6 0 = q11EdgeS000G025082P03LogH6 := by
  have hBridge1 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt2 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge6 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge8 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P03LogH5_exact : hsum (q11EdgeS000G025082P03LogY ^ 2) 5 1 = q11EdgeS000G025082P03LogH5 := by
  have hBridge1 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt2 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge6 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge8 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51812768528446306118409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3886414304627036716264201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH6)) = q11EdgeS000G025082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 5 0 q11EdgeS000G025082P03LogH6 q11EdgeS000G025082P03LogH5 q11EdgeS000G025082P03LogH6_exact hBridge32
theorem q11EdgeS000G025082P03LogH4_exact : hsum (q11EdgeS000G025082P03LogY ^ 2) 4 2 = q11EdgeS000G025082P03LogH4 := by
  have hBridge1 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt2 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge6 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge8 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogH4 = N3.frac (43216872267653420633971892) (384755016158076634910155899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42750557350897403878906211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51812768528446306118409 : Int) * (1 : Int) * (42750557350897403878906211 : Int) = (51812768528446306118409 : Int) * 3886414304627036716264201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH5) = N3.frac (51812768528446306118409) (42750557350897403878906211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42750557350897403878906211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384755016158076634910155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42750557350897403878906211 + (51812768528446306118409 : Int) * 9) * (384755016158076634910155899 : Int) = (43216872267653420633971892 : Int) * 9 * 42750557350897403878906211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH5)) = N3.frac (43216872267653420633971892) (384755016158076634910155899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384755016158076634910155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384755016158076634910155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43216872267653420633971892 : Int) * 384755016158076634910155899 = (43216872267653420633971892 : Int) * 384755016158076634910155899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH5)) = q11EdgeS000G025082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 4 1 q11EdgeS000G025082P03LogH5 q11EdgeS000G025082P03LogH4 q11EdgeS000G025082P03LogH5_exact hBridge32
theorem q11EdgeS000G025082P03LogH3_exact : hsum (q11EdgeS000G025082P03LogY ^ 2) 3 3 = q11EdgeS000G025082P03LogH3 := by
  have hBridge1 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt2 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge6 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge8 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogH3 = N3.frac (167887966574338575626420480118151576801159810110055) (1163024643335143307398521030620631208537577830966877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P03LogH4 = N3.frac (43216872267653420633971892) (384755016158076634910155899) := rfl
  have hInt19 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384755016158076634910155899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166146377619306186771217290088661601219653975852411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51812768528446306118409 : Int) * (43216872267653420633971892 : Int) * (166146377619306186771217290088661601219653975852411 : Int) = (248798422147484122171884289927139368786547751092 : Int) * 3886414304627036716264201 * 384755016158076634910155899 := rfl
  have hBridge23 : ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH4) = N3.frac (248798422147484122171884289927139368786547751092) (166146377619306186771217290088661601219653975852411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166146377619306186771217290088661601219653975852411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163024643335143307398521030620631208537577830966877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166146377619306186771217290088661601219653975852411 + (248798422147484122171884289927139368786547751092 : Int) * 7) * (1163024643335143307398521030620631208537577830966877 : Int) = (167887966574338575626420480118151576801159810110055 : Int) * 7 * 166146377619306186771217290088661601219653975852411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH4)) = N3.frac (167887966574338575626420480118151576801159810110055) (1163024643335143307398521030620631208537577830966877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163024643335143307398521030620631208537577830966877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163024643335143307398521030620631208537577830966877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167887966574338575626420480118151576801159810110055 : Int) * 1163024643335143307398521030620631208537577830966877 = (167887966574338575626420480118151576801159810110055 : Int) * 1163024643335143307398521030620631208537577830966877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH4)) = q11EdgeS000G025082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 3 2 q11EdgeS000G025082P03LogH4 q11EdgeS000G025082P03LogH3 q11EdgeS000G025082P03LogH4_exact hBridge32
theorem q11EdgeS000G025082P03LogH2_exact : hsum (q11EdgeS000G025082P03LogY ^ 2) 2 4 = q11EdgeS000G025082P03LogH2 := by
  have hBridge1 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt2 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge6 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge8 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogH2 = N3.frac (651927044606513863543757797446164632917909686428293426671337287169424197536) (3228568293208184549324780701787984609731815781030343053328084470982294193055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P03LogH3 = N3.frac (167887966574338575626420480118151576801159810110055) (1163024643335143307398521030620631208537577830966877) := rfl
  have hInt19 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163024643335143307398521030620631208537577830966877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (645713658641636909864956140357596921946363156206068610665616894196458838611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51812768528446306118409 : Int) * (167887966574338575626420480118151576801159810110055 : Int) * (645713658641636909864956140357596921946363156206068610665616894196458838611 : Int) = (1242677192975390735760331417713542194309306044444963201144078594593071785 : Int) * 3886414304627036716264201 * 1163024643335143307398521030620631208537577830966877 := rfl
  have hBridge23 : ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH3) = N3.frac (1242677192975390735760331417713542194309306044444963201144078594593071785) (645713658641636909864956140357596921946363156206068610665616894196458838611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (645713658641636909864956140357596921946363156206068610665616894196458838611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3228568293208184549324780701787984609731815781030343053328084470982294193055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 645713658641636909864956140357596921946363156206068610665616894196458838611 + (1242677192975390735760331417713542194309306044444963201144078594593071785 : Int) * 5) * (3228568293208184549324780701787984609731815781030343053328084470982294193055 : Int) = (651927044606513863543757797446164632917909686428293426671337287169424197536 : Int) * 5 * 645713658641636909864956140357596921946363156206068610665616894196458838611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH3)) = N3.frac (651927044606513863543757797446164632917909686428293426671337287169424197536) (3228568293208184549324780701787984609731815781030343053328084470982294193055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3228568293208184549324780701787984609731815781030343053328084470982294193055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3228568293208184549324780701787984609731815781030343053328084470982294193055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (651927044606513863543757797446164632917909686428293426671337287169424197536 : Int) * 3228568293208184549324780701787984609731815781030343053328084470982294193055 = (651927044606513863543757797446164632917909686428293426671337287169424197536 : Int) * 3228568293208184549324780701787984609731815781030343053328084470982294193055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH3)) = q11EdgeS000G025082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 2 3 q11EdgeS000G025082P03LogH3 q11EdgeS000G025082P03LogH2 q11EdgeS000G025082P03LogH3_exact hBridge32
theorem q11EdgeS000G025082P03LogH1_exact : hsum (q11EdgeS000G025082P03LogY ^ 2) 1 5 = q11EdgeS000G025082P03LogH1 := by
  have hBridge1 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt2 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge6 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge8 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogH1 = N3.frac (12648888433368479521220337031135133931687022745824064427428920481758203548364723938455143870945444727) (37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P03LogH2 = N3.frac (651927044606513863543757797446164632917909686428293426671337287169424197536) (3228568293208184549324780701787984609731815781030343053328084470982294193055) := rfl
  have hInt19 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3228568293208184549324780701787984609731815781030343053328084470982294193055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12547553998189585343175597376856427837379056039427123830411299158622113704912757748997070315479324055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51812768528446306118409 : Int) * (651927044606513863543757797446164632917909686428293426671337287169424197536 : Int) * (12547553998189585343175597376856427837379056039427123830411299158622113704912757748997070315479324055 : Int) = (33778145059631392681579884759568698102655568798980199005873774378696614483988729819357851822040224 : Int) * 3886414304627036716264201 * 3228568293208184549324780701787984609731815781030343053328084470982294193055 := rfl
  have hBridge23 : ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH2) = N3.frac (33778145059631392681579884759568698102655568798980199005873774378696614483988729819357851822040224) (12547553998189585343175597376856427837379056039427123830411299158622113704912757748997070315479324055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12547553998189585343175597376856427837379056039427123830411299158622113704912757748997070315479324055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12547553998189585343175597376856427837379056039427123830411299158622113704912757748997070315479324055 + (33778145059631392681579884759568698102655568798980199005873774378696614483988729819357851822040224 : Int) * 3) * (37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165 : Int) = (12648888433368479521220337031135133931687022745824064427428920481758203548364723938455143870945444727 : Int) * 3 * 12547553998189585343175597376856427837379056039427123830411299158622113704912757748997070315479324055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH2)) = N3.frac (12648888433368479521220337031135133931687022745824064427428920481758203548364723938455143870945444727) (37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12648888433368479521220337031135133931687022745824064427428920481758203548364723938455143870945444727 : Int) * 37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165 = (12648888433368479521220337031135133931687022745824064427428920481758203548364723938455143870945444727 : Int) * 37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH2)) = q11EdgeS000G025082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 1 4 q11EdgeS000G025082P03LogH2 q11EdgeS000G025082P03LogH1 q11EdgeS000G025082P03LogH2_exact hBridge32
theorem q11EdgeS000G025082P03LogH0_exact : hsum (q11EdgeS000G025082P03LogY ^ 2) 0 6 = q11EdgeS000G025082P03LogH0 := by
  have hBridge1 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt2 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge6 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge8 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P03LogH0 = N3.frac (48983451322824259256739995205291371755594345831742835394255897466678903724818009804790318969137844728026987169141992150214836) (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P03LogH1 = N3.frac (12648888433368479521220337031135133931687022745824064427428920481758203548364723938455143870945444727) (37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165) := rfl
  have hInt19 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51812768528446306118409 : Int) * (12648888433368479521220337031135133931687022745824064427428920481758203548364723938455143870945444727 : Int) * (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 : Int) = (218457976180087619021060923269425826285991652891682936960419980767628594496164105487053492578876330141690153375035875559781 : Int) * 3886414304627036716264201 * 37642661994568756029526792130569283512137168118281371491233897475866341114738273246991210946437972165 := rfl
  have hBridge23 : ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH1) = N3.frac (218457976180087619021060923269425826285991652891682936960419980767628594496164105487053492578876330141690153375035875559781) (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 + (218457976180087619021060923269425826285991652891682936960419980767628594496164105487053492578876330141690153375035875559781 : Int) * 1) * (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 : Int) = (48983451322824259256739995205291371755594345831742835394255897466678903724818009804790318969137844728026987169141992150214836 : Int) * 1 * 48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH1)) = N3.frac (48983451322824259256739995205291371755594345831742835394255897466678903724818009804790318969137844728026987169141992150214836) (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48983451322824259256739995205291371755594345831742835394255897466678903724818009804790318969137844728026987169141992150214836 : Int) * 48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 = (48983451322824259256739995205291371755594345831742835394255897466678903724818009804790318969137844728026987169141992150214836 : Int) * 48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P03LogY ^ 2) * q11EdgeS000G025082P03LogH1)) = q11EdgeS000G025082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 0 5 q11EdgeS000G025082P03LogH1 q11EdgeS000G025082P03LogH0 q11EdgeS000G025082P03LogH1_exact hBridge32
theorem q11EdgeS000G025082P03LogP0_exact : (q11EdgeS000G025082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P03LogP0 := by
  have hBridge1 : q11EdgeS000G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P03LogP1_exact : (q11EdgeS000G025082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P03LogP1 := by
  have hBridge1 : q11EdgeS000G025082P03LogP1 = N3.frac (51812768528446306118409) (3886414304627036716264201) := rfl
  have hBridge2 : q11EdgeS000G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt4 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge8 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge10 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51812768528446306118409 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1 * 3886414304627036716264201 := rfl
  have hBridge15 : (q11EdgeS000G025082P03LogP0 * (q11EdgeS000G025082P03LogY ^ 2)) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51812768528446306118409 : Int) * 3886414304627036716264201 = (51812768528446306118409 : Int) * 3886414304627036716264201 := rfl
  have hBridge19 : (q11EdgeS000G025082P03LogP0 * (q11EdgeS000G025082P03LogY ^ 2)) = q11EdgeS000G025082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 0 q11EdgeS000G025082P03LogP0 q11EdgeS000G025082P03LogP1 q11EdgeS000G025082P03LogP0_exact hBridge19
theorem q11EdgeS000G025082P03LogP2_exact : (q11EdgeS000G025082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P03LogP2 := by
  have hBridge1 : q11EdgeS000G025082P03LogP2 = N3.frac (2684562982582355997995710542415233308328691281) (15104216147209653342837935462605600110877634168401) := rfl
  have hBridge2 : q11EdgeS000G025082P03LogP1 = N3.frac (51812768528446306118409) (3886414304627036716264201) := rfl
  have hBridge3 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt4 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge8 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge10 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge9.trans hBridge8
  have hInt11 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15104216147209653342837935462605600110877634168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51812768528446306118409 : Int) * (51812768528446306118409 : Int) * (15104216147209653342837935462605600110877634168401 : Int) = (2684562982582355997995710542415233308328691281 : Int) * 3886414304627036716264201 * 3886414304627036716264201 := rfl
  have hBridge15 : (q11EdgeS000G025082P03LogP1 * (q11EdgeS000G025082P03LogY ^ 2)) = N3.frac (2684562982582355997995710542415233308328691281) (15104216147209653342837935462605600110877634168401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15104216147209653342837935462605600110877634168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15104216147209653342837935462605600110877634168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2684562982582355997995710542415233308328691281 : Int) * 15104216147209653342837935462605600110877634168401 = (2684562982582355997995710542415233308328691281 : Int) * 15104216147209653342837935462605600110877634168401 := rfl
  have hBridge19 : (q11EdgeS000G025082P03LogP1 * (q11EdgeS000G025082P03LogY ^ 2)) = q11EdgeS000G025082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 1 q11EdgeS000G025082P03LogP1 q11EdgeS000G025082P03LogP2 q11EdgeS000G025082P03LogP1_exact hBridge19
theorem q11EdgeS000G025082P03LogP3_exact : (q11EdgeS000G025082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P03LogP3 := by
  have hBridge1 : q11EdgeS000G025082P03LogP3 = N3.frac (139094640416575043905425001451685474421567398617377110064749991891929) (58701241694694264533177830941599720176942105109642600969601535836041712601) := rfl
  have hBridge2 : q11EdgeS000G025082P03LogP2 = N3.frac (2684562982582355997995710542415233308328691281) (15104216147209653342837935462605600110877634168401) := rfl
  have hBridge3 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt4 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge8 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge10 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge9.trans hBridge8
  have hInt11 : (15104216147209653342837935462605600110877634168401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58701241694694264533177830941599720176942105109642600969601535836041712601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2684562982582355997995710542415233308328691281 : Int) * (51812768528446306118409 : Int) * (58701241694694264533177830941599720176942105109642600969601535836041712601 : Int) = (139094640416575043905425001451685474421567398617377110064749991891929 : Int) * 15104216147209653342837935462605600110877634168401 * 3886414304627036716264201 := rfl
  have hBridge15 : (q11EdgeS000G025082P03LogP2 * (q11EdgeS000G025082P03LogY ^ 2)) = N3.frac (139094640416575043905425001451685474421567398617377110064749991891929) (58701241694694264533177830941599720176942105109642600969601535836041712601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58701241694694264533177830941599720176942105109642600969601535836041712601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58701241694694264533177830941599720176942105109642600969601535836041712601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139094640416575043905425001451685474421567398617377110064749991891929 : Int) * 58701241694694264533177830941599720176942105109642600969601535836041712601 = (139094640416575043905425001451685474421567398617377110064749991891929 : Int) * 58701241694694264533177830941599720176942105109642600969601535836041712601 := rfl
  have hBridge19 : (q11EdgeS000G025082P03LogP2 * (q11EdgeS000G025082P03LogY ^ 2)) = q11EdgeS000G025082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 2 q11EdgeS000G025082P03LogP2 q11EdgeS000G025082P03LogP3 q11EdgeS000G025082P03LogP2_exact hBridge19
theorem q11EdgeS000G025082P03LogP4_exact : (q11EdgeS000G025082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P03LogP4 := by
  have hBridge1 : q11EdgeS000G025082P03LogP4 = N3.frac (7206878407451475033469039942311732446159901249753084842461171633455958603948813054205420961) (228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801) := rfl
  have hBridge2 : q11EdgeS000G025082P03LogP3 = N3.frac (139094640416575043905425001451685474421567398617377110064749991891929) (58701241694694264533177830941599720176942105109642600969601535836041712601) := rfl
  have hBridge3 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt4 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge8 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge10 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge9.trans hBridge8
  have hInt11 : (58701241694694264533177830941599720176942105109642600969601535836041712601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139094640416575043905425001451685474421567398617377110064749991891929 : Int) * (51812768528446306118409 : Int) * (228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801 : Int) = (7206878407451475033469039942311732446159901249753084842461171633455958603948813054205420961 : Int) * 58701241694694264533177830941599720176942105109642600969601535836041712601 * 3886414304627036716264201 := rfl
  have hBridge15 : (q11EdgeS000G025082P03LogP3 * (q11EdgeS000G025082P03LogY ^ 2)) = N3.frac (7206878407451475033469039942311732446159901249753084842461171633455958603948813054205420961) (228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7206878407451475033469039942311732446159901249753084842461171633455958603948813054205420961 : Int) * 228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801 = (7206878407451475033469039942311732446159901249753084842461171633455958603948813054205420961 : Int) * 228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801 := rfl
  have hBridge19 : (q11EdgeS000G025082P03LogP3 * (q11EdgeS000G025082P03LogY ^ 2)) = q11EdgeS000G025082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 3 q11EdgeS000G025082P03LogP3 q11EdgeS000G025082P03LogP4 q11EdgeS000G025082P03LogP3_exact hBridge19
theorem q11EdgeS000G025082P03LogP5_exact : (q11EdgeS000G025082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P03LogP5 := by
  have hBridge1 : q11EdgeS000G025082P03LogP5 = N3.frac (373408322737941020229177722749593407030079116519100270200906079037645742606775944544470774509037524950829756571049) (886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001) := rfl
  have hBridge2 : q11EdgeS000G025082P03LogP4 = N3.frac (7206878407451475033469039942311732446159901249753084842461171633455958603948813054205420961) (228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801) := rfl
  have hBridge3 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt4 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge8 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge10 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge9.trans hBridge8
  have hInt11 : (228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7206878407451475033469039942311732446159901249753084842461171633455958603948813054205420961 : Int) * (51812768528446306118409 : Int) * (886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001 : Int) = (373408322737941020229177722749593407030079116519100270200906079037645742606775944544470774509037524950829756571049 : Int) * 228137345421628824421374497761025960679619200716856796916569075611311158271141049981764914826896801 * 3886414304627036716264201 := rfl
  have hBridge15 : (q11EdgeS000G025082P03LogP4 * (q11EdgeS000G025082P03LogY ^ 2)) = N3.frac (373408322737941020229177722749593407030079116519100270200906079037645742606775944544470774509037524950829756571049) (886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (373408322737941020229177722749593407030079116519100270200906079037645742606775944544470774509037524950829756571049 : Int) * 886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001 = (373408322737941020229177722749593407030079116519100270200906079037645742606775944544470774509037524950829756571049 : Int) * 886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001 := rfl
  have hBridge19 : (q11EdgeS000G025082P03LogP4 * (q11EdgeS000G025082P03LogY ^ 2)) = q11EdgeS000G025082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 4 q11EdgeS000G025082P03LogP4 q11EdgeS000G025082P03LogP5 q11EdgeS000G025082P03LogP4_exact hBridge19
theorem q11EdgeS000G025082P03LogP6_exact : (q11EdgeS000G025082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P03LogP6 := by
  have hBridge1 : q11EdgeS000G025082P03LogP6 = N3.frac (19347318992616311703553336452650104561610562205905455613943614402148041342479612772609683122929241515397637199201678140384871240815341041) (3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201) := rfl
  have hBridge2 : q11EdgeS000G025082P03LogP5 = N3.frac (373408322737941020229177722749593407030079116519100270200906079037645742606775944544470774509037524950829756571049) (886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001) := rfl
  have hBridge3 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hInt4 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge8 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge10 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge9.trans hBridge8
  have hInt11 : (886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (373408322737941020229177722749593407030079116519100270200906079037645742606775944544470774509037524950829756571049 : Int) * (51812768528446306118409 : Int) * (3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201 : Int) = (19347318992616311703553336452650104561610562205905455613943614402148041342479612772609683122929241515397637199201678140384871240815341041 : Int) * 886636242666257666140344259673126289623788257797293681041735954289295911460397194532786645028344879961550854832126477721001 * 3886414304627036716264201 := rfl
  have hBridge15 : (q11EdgeS000G025082P03LogP5 * (q11EdgeS000G025082P03LogY ^ 2)) = N3.frac (19347318992616311703553336452650104561610562205905455613943614402148041342479612772609683122929241515397637199201678140384871240815341041) (3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19347318992616311703553336452650104561610562205905455613943614402148041342479612772609683122929241515397637199201678140384871240815341041 : Int) * 3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201 = (19347318992616311703553336452650104561610562205905455613943614402148041342479612772609683122929241515397637199201678140384871240815341041 : Int) * 3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201 := rfl
  have hBridge19 : (q11EdgeS000G025082P03LogP5 * (q11EdgeS000G025082P03LogY ^ 2)) = q11EdgeS000G025082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03LogY ^ 2) 5 q11EdgeS000G025082P03LogP5 q11EdgeS000G025082P03LogP6 q11EdgeS000G025082P03LogP5_exact hBridge19
def q11EdgeS000G025082P03LogPositive : QI := ⟨((634601450839 : Rat) / 549755813888), ((1269202901683 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P03LogPositive_exact : logPos q11EdgeS000G025082P03LogArgument q11EdgeS000G025082P03LogK = q11EdgeS000G025082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P03LogArgument q11EdgeS000G025082P03LogK q11EdgeS000G025082P03LogDown q11EdgeS000G025082P03LogUp q11EdgeS000G025082P03LogY q11EdgeS000G025082P03LogH0 q11EdgeS000G025082P03LogP6 q11EdgeS000G025082P03LogPositive
    q11EdgeS000G025082P03LogDown_exact q11EdgeS000G025082P03LogUp_exact q11EdgeS000G025082P03LogY_exact q11EdgeS000G025082P03LogH0_exact q11EdgeS000G025082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P03LogDown = N3.frac (871887445123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P03LogUp = N3.frac (217971861281) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G025082P03LogY = N3.frac (-227624182653) (1971399072899) := rfl
  have hBridge7 : q11EdgeS000G025082P03LogH0 = N3.frac (48983451322824259256739995205291371755594345831742835394255897466678903724818009804790318969137844728026987169141992150214836) (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055) := rfl
  have hBridge8 : q11EdgeS000G025082P03LogP6 = N3.frac (19347318992616311703553336452650104561610562205905455613943614402148041342479612772609683122929241515397637199201678140384871240815341041) (3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871887445123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871887445122 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971399072899 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971399072898 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227624182653 : Int) * 1 < (0 : Int) * 1971399072899 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227624182652 rfl
  have hBridge16 : q11EdgeS000G025082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082P03LogY) = N3.frac (227624182653) (1971399072899) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227624182653) (1971399072899))
  have hInt18 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227624182653 : Int) * (48983451322824259256739995205291371755594345831742835394255897466678903724818009804790318969137844728026987169141992150214836 : Int) * (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 : Int) = (-11149818070880883656875610689939587436580332650178680369106217671977758762759776712989536439397163438307168035702064226492794042854439908 : Int) * 1971399072899 * 48764993346644171637718934282021945929308354178851152457295477485911275130321845699303265476558968397885297015766956274655055 := rfl
  have hBridge22 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0) = N3.frac (-11149818070880883656875610689939587436580332650178680369106217671977758762759776712989536439397163438307168035702064226492794042854439908) (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11149818070880883656875610689939587436580332650178680369106217671977758762759776712989536439397163438307168035702064226492794042854439908 : Int) * (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 : Int) = (-22299636141761767313751221379879174873160665300357360738212435343955517525519553425979072878794326876614336071404128452985588085708879816 : Int) * 1 * 96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) = N3.frac (-22299636141761767313751221379879174873160665300357360738212435343955517525519553425979072878794326876614336071404128452985588085708879816) (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6793117455152161618220533229922419697289843467346814704839462628875443083233054093369045478990568703592289052488950348537687537285285570542696102017944417967699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227624182653 : Int) * (19347318992616311703553336452650104561610562205905455613943614402148041342479612772609683122929241515397637199201678140384871240815341041 : Int) * (6793117455152161618220533229922419697289843467346814704839462628875443083233054093369045478990568703592289052488950348537687537285285570542696102017944417967699 : Int) = (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773 : Int) * 1971399072899 * 3445835776498912369959769875213062177739170899619506397982887138687274143929999089487233104237530118347722077092642661663686622882630278813082185201 := rfl
  have hBridge32 : ((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) = N3.frac (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773) (6793117455152161618220533229922419697289843467346814704839462628875443083233054093369045478990568703592289052488950348537687537285285570542696102017944417967699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971399072899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227624182653 : Int) * (-227624182653 : Int) * (3886414304627036716264201 : Int) = (51812768528446306118409 : Int) * 1971399072899 * 1971399072899 := rfl
  have hBridge37 : (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) = N3.frac (51812768528446306118409) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082P03LogY ^ 2) = (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogY) := pow_two q11EdgeS000G025082P03LogY
  have hBridge39 : (q11EdgeS000G025082P03LogY ^ 2) = N3.frac (51812768528446306118409) (3886414304627036716264201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3886414304627036716264201 - (51812768528446306118409 : Int) * 1) * (3886414304627036716264201 : Int) = (3834601536098590410145792 : Int) * 1 * 3886414304627036716264201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2)) = N3.frac (3834601536098590410145792) (3886414304627036716264201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6793117455152161618220533229922419697289843467346814704839462628875443083233054093369045478990568703592289052488950348537687537285285570542696102017944417967699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3886414304627036716264201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6702553198564462504306055316517429938313899962923958135894300118209639566299958122471225275752622960820640143646699915225020538510985996815039027429942658859008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3834601536098590410145792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773 : Int) * 3886414304627036716264201 * (6702553198564462504306055316517429938313899962923958135894300118209639566299958122471225275752622960820640143646699915225020538510985996815039027429942658859008 : Int) = (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773 : Int) * 6793117455152161618220533229922419697289843467346814704839462628875443083233054093369045478990568703592289052488950348537687537285285570542696102017944417967699 * (3834601536098590410145792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))) = N3.frac (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773) (6702553198564462504306055316517429938313899962923958135894300118209639566299958122471225275752622960820640143646699915225020538510985996815039027429942658859008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6702553198564462504306055316517429938313899962923958135894300118209639566299958122471225275752622960820640143646699915225020538510985996815039027429942658859008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773 : Int) * (3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504 : Int) = (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773 : Int) * 1 * 6702553198564462504306055316517429938313899962923958135894300118209639566299958122471225275752622960820640143646699915225020538510985996815039027429942658859008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2)))) = N3.frac (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773) (3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G025082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G025082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G025082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((217971861281 : Int) * 1099511627776 - (871887445123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G025082P03LogUp - q11EdgeS000G025082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871887445123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871887445123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871887445123 : Int) = (1 : Int) * 1099511627776 * (871887445123 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082P03LogUp - q11EdgeS000G025082P03LogDown) / q11EdgeS000G025082P03LogDown) = N3.frac (1) (871887445123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22299636141761767313751221379879174873160665300357360738212435343955517525519553425979072878794326876614336071404128452985588085708879816 : Int) * 3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504 - (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773 : Int) * 96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445) * (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) = (-42755109502061873952323786690809517642062389478841832253986779072015703116325830910476040714435164929051740124075802201352923779053227451962961004522775696964651 : Int) * 96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 * 3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) = N3.frac (-42755109502061873952323786690809517642062389478841832253986779072015703116325830910476040714435164929051740124075802201352923779053227451962961004522775696964651) (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42755109502061873952323786690809517642062389478841832253986779072015703116325830910476040714435164929051740124075802201352923779053227451962961004522775696964651 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720) * (17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 : Int) = (20291038738777938005714614260778540377564756829201553519722743211563536350048819649203631259158310232573056657309516094176954093641223440275873241387552990779980305304986962373 : Int) * 184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) + ((q11EdgeS000G025082P03LogK : Rat) * L2.lo)) = N3.frac (20291038738777938005714614260778540377564756829201553519722743211563536350048819649203631259158310232573056657309516094176954093641223440275873241387552990779980305304986962373) (17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22299636141761767313751221379879174873160665300357360738212435343955517525519553425979072878794326876614336071404128452985588085708879816 : Int) * 3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504 + (4403917672221151293556806245825590486631591103411042023917485538317547158086774705681218266650097123095622281755710130811083307037237937761071161773 : Int) * 96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445) * (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) = (-42755109501577443008379460048518268955021574525312357232611564449384779707110900723086495496810230919720229440535283750359795664664008288188864831369057869169621 : Int) * 96135262673500223299440937542716372408210396420482694387230010004631015126087402015092987890731623716294913889026228985294046238023854445 * 3351276599282231252153027658258714969156949981461979067947150059104819783149979061235612637876311480410320071823349957612510269255492998407519513714971329429504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) = N3.frac (-42755109501577443008379460048518268955021574525312357232611564449384779707110900723086495496810230919720229440535283750359795664664008288188864831369057869169621) (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871887445123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42755109501577443008379460048518268955021574525312357232611564449384779707110900723086495496810230919720229440535283750359795664664008288188864831369057869169621 : Int) * 871887445123 + (1 : Int) * 184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720) * (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) = (-42755109501366039330081832920239333381604847268993882780380822107278096492775083497607416222266907332448745871703557855988209705353649149098522796676378583040981 : Int) * 184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 * 871887445123 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) + ((q11EdgeS000G025082P03LogUp - q11EdgeS000G025082P03LogDown) / q11EdgeS000G025082P03LogDown)) = N3.frac (-42755109501366039330081832920239333381604847268993882780380822107278096492775083497607416222266907332448745871703557855988209705353649149098522796676378583040981) (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42755109501366039330081832920239333381604847268993882780380822107278096492775083497607416222266907332448745871703557855988209705353649149098522796676378583040981 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720) * (17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 : Int) = (20291038738844297966519610197791330075039653761064995761411778766706742404834064964695322340044650878681580182789656647480658286909059705668349736888546847567518561617228215867 : Int) * 184320212960522718868416521204229323303632248980408848737093253250765088073248848367958695083197131422567603950284247668688064809052114912413573254323423118622720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) + ((q11EdgeS000G025082P03LogUp - q11EdgeS000G025082P03LogDown) / q11EdgeS000G025082P03LogDown)) + ((q11EdgeS000G025082P03LogK : Rat) * L2.hi)) = N3.frac (20291038738844297966519610197791330075039653761064995761411778766706742404834064964695322340044650878681580182789656647480658286909059705668349736888546847567518561617228215867) (17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269202901678 : Int) * 17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 ≤ (20291038738777938005714614260778540377564756829201553519722743211563536350048819649203631259158310232573056657309516094176954093641223440275873241387552990779980305304986962373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7100239705934853027153175274063482705316877251563774788599015243672402915292325910944140429629946181535511947858647961488381408797289245274272176110440143107663129194893672448 rfl
  have hInt115 : (20291038738777938005714614260778540377564756829201553519722743211563536350048819649203631259158310232573056657309516094176954093641223440275873241387552990779980305304986962373 : Int) * 1099511627776 < ((1269202901678 : Int)+1) * 17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10477905603563239516297802166220228089478373543839595948199581448485827682513541128541666520290434546477298182287783739092984635156808017338411430449639728892336870805106327551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) + ((q11EdgeS000G025082P03LogK : Rat) * L2.lo))) = N3.frac (1269202901678) 1099511627776 := root129_rdn_cert (1269202901678 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269202901683 : Int)-1) * 17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 < (20291038738844297966519610197791330075039653761064995761411778766706742404834064964695322340044650878681580182789656647480658286909059705668349736888546847567518561617228215867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9751206991795124871348032714315161977137414176020182688450926559343591467816787901282197276762684718143823151498013189478470140107467266941233852112535044852750673201481121791 rfl
  have hInt119 : (20291038738844297966519610197791330075039653761064995761411778766706742404834064964695322340044650878681580182789656647480658286909059705668349736888546847567518561617228215867 : Int) * 1099511627776 ≤ (1269202901683 : Int) * 17578145309498092543450977440283710794795250795403370736798596692158230597805867039485806949920380728012810130146431700581366043954097262612683606560079872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7826938317702967672102944725968548817657836619383188048347670132814639129989079138203609673157696009868986978648418511102895903846629995671449754447544827147249326798518878208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) + ((q11EdgeS000G025082P03LogUp - q11EdgeS000G025082P03LogDown) / q11EdgeS000G025082P03LogDown)) + ((q11EdgeS000G025082P03LogK : Rat) * L2.hi))) = N3.frac (1269202901683) 1099511627776 := root129_rup_cert (1269202901683 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082P03LogPositive.lo = N3.frac (634601450839) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G025082P03LogPositive.hi = N3.frac (1269202901683) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269202901678 : Int) * 549755813888 = (634601450839 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) + ((q11EdgeS000G025082P03LogK : Rat) * L2.lo))) = q11EdgeS000G025082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269202901683 : Int) * 1099511627776 = (1269202901683 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082P03LogY * q11EdgeS000G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P03LogY) * q11EdgeS000G025082P03LogP6) / ((1 : Rat) - (q11EdgeS000G025082P03LogY ^ 2))))) + ((q11EdgeS000G025082P03LogUp - q11EdgeS000G025082P03LogDown) / q11EdgeS000G025082P03LogDown)) + ((q11EdgeS000G025082P03LogK : Rat) * L2.hi))) = q11EdgeS000G025082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082P03LogValue : QI := ⟨((634601450839 : Rat) / 549755813888), ((1269202901683 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P03LogValue_exact : logI q11EdgeS000G025082P03LogArgument = q11EdgeS000G025082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P03LogArgument q11EdgeS000G025082P03LogK q11EdgeS000G025082P03LogPositive q11EdgeS000G025082P03LogValue q11EdgeS000G025082P03LogK_exact q11EdgeS000G025082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P03LogArgument = N3.frac (4959899689399939375474673931184796127540961) (1563695925317447983015570503568565626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563695925317447983015570503568565626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563695925317447983015570503568565626562499 rfl
  have hInt7 : (0 : Int) * 1563695925317447983015570503568565626562500 < (4959899689399939375474673931184796127540961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4959899689399939375474673931184796127540960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P03LogPositive.lo = N3.frac (634601450839) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G025082P03LogPositive.hi = N3.frac (1269202901683) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082P03LogValue.lo = N3.frac (634601450839) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G025082P03LogValue.hi = N3.frac (1269202901683) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634601450839 : Int) * 549755813888 = (634601450839 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G025082P03LogPositive.lo = q11EdgeS000G025082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269202901683 : Int) * 1099511627776 = (1269202901683 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082P03LogPositive.hi = q11EdgeS000G025082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P03AtanMagnitude : Rat := ((2226379238408503670031 : Rat) / 55992644012500000000)
def q11EdgeS000G025082P03AtanReduced : Rat := ((55992644012500000000 : Rat) / 2226379238408503670031)
def q11EdgeS000G025082P03AtanRatio : Rat := ((55992644012500000000 : Rat) / 2226379238408503670031)
def q11EdgeS000G025082P03AtanDown : Rat := ((13826162699 : Rat) / 549755813888)
def q11EdgeS000G025082P03AtanUp : Rat := ((27652325399 : Rat) / 1099511627776)
def q11EdgeS000G025082P03AtanIndex : Nat := 0
theorem q11EdgeS000G025082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P03AtanArgument = q11EdgeS000G025082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P03AtanArgument = N3.frac (2226379238408503670031) (55992644012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (55992644012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55992644012499999999 rfl
  have hInt5 : (0 : Int) * 55992644012500000000 ≤ (2226379238408503670031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226379238408503670031 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P03AtanMagnitude = N3.frac (2226379238408503670031) (55992644012500000000) := rfl
  have hInt8 : (55992644012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55992644012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226379238408503670031 : Int) * 55992644012500000000 = (2226379238408503670031 : Int) * 55992644012500000000 := rfl
  have hBridge11 : q11EdgeS000G025082P03AtanArgument = q11EdgeS000G025082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P03AtanMagnitude = q11EdgeS000G025082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P03AtanMagnitude = N3.frac (2226379238408503670031) (55992644012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (55992644012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55992644012499999999 rfl
  have hInt5 : (1 : Int) * 55992644012500000000 < (2226379238408503670031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170386594396003670030 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (55992644012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 55992644012500000000 * (2226379238408503670031 : Int) = (55992644012500000000 : Int) * 1 * (2226379238408503670031 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P03AtanMagnitude) = N3.frac (55992644012500000000) (2226379238408503670031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P03AtanReduced = N3.frac (55992644012500000000) (2226379238408503670031) := rfl
  have hInt14 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (55992644012500000000 : Int) * 2226379238408503670031 = (55992644012500000000 : Int) * 2226379238408503670031 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P03AtanMagnitude) = q11EdgeS000G025082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P03AtanIndex_exact : atIdx q11EdgeS000G025082P03AtanReduced = q11EdgeS000G025082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P03AtanReduced = N3.frac (55992644012500000000) (2226379238408503670031) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226379238408503670031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226379238408503670030 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (55992644012500000000 : Int) * 8 < (1 : Int) * 2226379238408503670031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1778438086308503670030 rfl
  have hBridge13 : q11EdgeS000G025082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P03AtanIndex]
theorem q11EdgeS000G025082P03AtanRatio_exact : (q11EdgeS000G025082P03AtanReduced - (q11EdgeS000G025082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P03AtanReduced * ((q11EdgeS000G025082P03AtanIndex : Rat) / 4)) = q11EdgeS000G025082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P03AtanReduced = N3.frac (55992644012500000000) (2226379238408503670031) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((55992644012500000000 : Int) * 1 - (0 : Int) * 2226379238408503670031) * (2226379238408503670031 : Int) = (55992644012500000000 : Int) * 2226379238408503670031 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P03AtanReduced - ((q11EdgeS000G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (55992644012500000000) (2226379238408503670031) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55992644012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226379238408503670031 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P03AtanReduced * ((q11EdgeS000G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P03AtanReduced * ((q11EdgeS000G025082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (55992644012500000000 : Int) * 1 * (2226379238408503670031 : Int) = (55992644012500000000 : Int) * 2226379238408503670031 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P03AtanReduced - ((q11EdgeS000G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P03AtanReduced * ((q11EdgeS000G025082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (55992644012500000000) (2226379238408503670031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P03AtanRatio = N3.frac (55992644012500000000) (2226379238408503670031) := rfl
  have hInt35 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226379238408503670031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (55992644012500000000 : Int) * 2226379238408503670031 = (55992644012500000000 : Int) * 2226379238408503670031 := rfl
  have hBridge38 : ((q11EdgeS000G025082P03AtanReduced - ((q11EdgeS000G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P03AtanReduced * ((q11EdgeS000G025082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P03AtanDown_exact : rdn q11EdgeS000G025082P03AtanRatio = q11EdgeS000G025082P03AtanDown := by
  have hBridge1 : q11EdgeS000G025082P03AtanRatio = N3.frac (55992644012500000000) (2226379238408503670031) := rfl
  have hInt2 : 0 < (2226379238408503670031 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27652325398 : Int) * 2226379238408503670031 ≤ (55992644012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1842611957225567252662 rfl
  have hInt4 : (55992644012500000000 : Int) * 1099511627776 < ((27652325398 : Int)+1) * 2226379238408503670031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383767281182936417368 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P03AtanRatio) = N3.frac (27652325398) 1099511627776 := root129_rdn_cert (27652325398 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27652325398 : Int) * 549755813888 = (13826162699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P03AtanRatio) = q11EdgeS000G025082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P03AtanUp_exact : rup q11EdgeS000G025082P03AtanRatio = q11EdgeS000G025082P03AtanUp := by
  have hBridge1 : q11EdgeS000G025082P03AtanRatio = N3.frac (55992644012500000000) (2226379238408503670031) := rfl
  have hInt2 : 0 < (2226379238408503670031 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27652325399 : Int)-1) * 2226379238408503670031 < (55992644012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842611957225567252661 rfl
  have hInt4 : (55992644012500000000 : Int) * 1099511627776 ≤ (27652325399 : Int) * 2226379238408503670031 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383767281182936417369 rfl
  have hBridge5 : (rup q11EdgeS000G025082P03AtanRatio) = N3.frac (27652325399) 1099511627776 := root129_rup_cert (27652325399 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P03AtanUp = N3.frac (27652325399) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27652325399 : Int) * 1099511627776 = (27652325399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P03AtanRatio) = q11EdgeS000G025082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P03AtanH0 : Rat := ((8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G025082P03AtanH1 : Rat := ((9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G025082P03AtanH2 : Rat := ((19123001658814736426893271460229547403002242429756847454284307110770898317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G025082P03AtanH3 : Rat := ((9038594977129358670124488402093215039732459770639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G025082P03AtanH4 : Rat := ((3322825538965417259760575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G025082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P03AtanP1 : Rat := ((191162774979218964601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G025082P03AtanP2 : Rat := ((36543206537755504211939706982254491089201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G025082P03AtanP3 : Rat := ((6985700768396078788024517156379231623572517648623583952373801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G025082P03AtanP4 : Rat := ((1335405944061056625282543053901832361223278256409478506681644694717246711338818401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G025082P03AtanP5 : Rat := ((255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G025082P03AtanP6 : Rat := ((48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G025082P03AtanH6_exact : hsum (-q11EdgeS000G025082P03AtanDown ^ 2) 6 0 = q11EdgeS000G025082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge8 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (-191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P03AtanH5_exact : hsum (-q11EdgeS000G025082P03AtanDown ^ 2) 5 1 = q11EdgeS000G025082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge8 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (-191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-191162774979218964601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH6)) = q11EdgeS000G025082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P03AtanDown ^ 2) 5 0 q11EdgeS000G025082P03AtanH6 q11EdgeS000G025082P03AtanH5 q11EdgeS000G025082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_292237d7264d4375 : q11EdgeS000G025082P03AtanH4 = N3.frac (3322825538965417259760575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanH4_exact : hsum (-q11EdgeS000G025082P03AtanDown ^ 2) 4 2 = q11EdgeS000G025082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge8 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (-191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P03AtanH4 = N3.frac (3322825538965417259760575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_292237d7264d4375
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-191162774979218964601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-191162774979218964601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH5) = N3.frac (-191162774979218964601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-191162774979218964601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322825538965417259760575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH5)) = N3.frac (3322825538965417259760575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322825538965417259760575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322825538965417259760575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH5)) = q11EdgeS000G025082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P03AtanDown ^ 2) 4 1 q11EdgeS000G025082P03AtanH5 q11EdgeS000G025082P03AtanH4 q11EdgeS000G025082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92b055e7d373aee4 : q11EdgeS000G025082P03AtanH3 = N3.frac (9038594977129358670124488402093215039732459770639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanH3_exact : hsum (-q11EdgeS000G025082P03AtanDown ^ 2) 3 3 = q11EdgeS000G025082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge8 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (-191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P03AtanH3 = N3.frac (9038594977129358670124488402093215039732459770639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92b055e7d373aee4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P03AtanH4 = N3.frac (3322825538965417259760575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_292237d7264d4375
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-191162774979218964601 : Int) * (3322825538965417259760575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-635200550800448037258785762683734912660405575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH4) = N3.frac (-635200550800448037258785762683734912660405575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-635200550800448037258785762683734912660405575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038594977129358670124488402093215039732459770639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH4)) = N3.frac (9038594977129358670124488402093215039732459770639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038594977129358670124488402093215039732459770639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038594977129358670124488402093215039732459770639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH4)) = q11EdgeS000G025082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P03AtanDown ^ 2) 3 2 q11EdgeS000G025082P03AtanH4 q11EdgeS000G025082P03AtanH3 q11EdgeS000G025082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d07e96ef7a533814 : q11EdgeS000G025082P03AtanH2 = N3.frac (19123001658814736426893271460229547403002242429756847454284307110770898317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanH2_exact : hsum (-q11EdgeS000G025082P03AtanDown ^ 2) 2 4 = q11EdgeS000G025082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge8 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (-191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P03AtanH2 = N3.frac (19123001658814736426893271460229547403002242429756847454284307110770898317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d07e96ef7a533814
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P03AtanH3 = N3.frac (9038594977129358670124488402093215039732459770639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_92b055e7d373aee4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-191162774979218964601 : Int) * (9038594977129358670124488402093215039732459770639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1727842897741278375174358000473430238446328219892815325242007520150039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH3) = N3.frac (-1727842897741278375174358000473430238446328219892815325242007520150039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1727842897741278375174358000473430238446328219892815325242007520150039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19123001658814736426893271460229547403002242429756847454284307110770898317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH3)) = N3.frac (19123001658814736426893271460229547403002242429756847454284307110770898317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19123001658814736426893271460229547403002242429756847454284307110770898317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19123001658814736426893271460229547403002242429756847454284307110770898317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH3)) = q11EdgeS000G025082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P03AtanDown ^ 2) 2 3 q11EdgeS000G025082P03AtanH3 q11EdgeS000G025082P03AtanH2 q11EdgeS000G025082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5dea411845020d18 : q11EdgeS000G025082P03AtanH1 = N3.frac (9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanH1_exact : hsum (-q11EdgeS000G025082P03AtanDown ^ 2) 1 5 = q11EdgeS000G025082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge8 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (-191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P03AtanH1 = N3.frac (9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5dea411845020d18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P03AtanH2 = N3.frac (19123001658814736426893271460229547403002242429756847454284307110770898317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d07e96ef7a533814
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-191162774979218964601 : Int) * (19123001658814736426893271460229547403002242429756847454284307110770898317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3655606063031232451851537643095658568742005348847523415803516968337072091241432222895393476517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH2) = N3.frac (-3655606063031232451851537643095658568742005348847523415803516968337072091241432222895393476517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3655606063031232451851537643095658568742005348847523415803516968337072091241432222895393476517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH2)) = N3.frac (9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH2)) = q11EdgeS000G025082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P03AtanDown ^ 2) 1 4 q11EdgeS000G025082P03AtanH2 q11EdgeS000G025082P03AtanH1 q11EdgeS000G025082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ccaa6e08ebddaee : q11EdgeS000G025082P03AtanH0 = N3.frac (8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanH0_exact : hsum (-q11EdgeS000G025082P03AtanDown ^ 2) 0 6 = q11EdgeS000G025082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge8 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (-191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P03AtanH0 = N3.frac (8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ccaa6e08ebddaee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P03AtanH1 = N3.frac (9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5dea411845020d18
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-191162774979218964601 : Int) * (9633317153658262303353812800739063295986428788877456965993700612073318331333132924326015584694363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1841531639348224518807040390544978530327634281905708217277181310839719804045507544231196697701430639855165759901244163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH1) = N3.frac (-1841531639348224518807040390544978530327634281905708217277181310839719804045507544231196697701430639855165759901244163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1841531639348224518807040390544978530327634281905708217277181310839719804045507544231196697701430639855165759901244163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH1)) = N3.frac (8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P03AtanDown ^ 2)) * q11EdgeS000G025082P03AtanH1)) = q11EdgeS000G025082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P03AtanDown ^ 2) 0 5 q11EdgeS000G025082P03AtanH1 q11EdgeS000G025082P03AtanH0 q11EdgeS000G025082P03AtanH1_exact hBridge33
theorem q11EdgeS000G025082P03AtanP0_exact : (q11EdgeS000G025082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e9fee45864618529 : q11EdgeS000G025082P03AtanP1 = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanP1_exact : (q11EdgeS000G025082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P03AtanP1 = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9fee45864618529
  have hBridge2 : q11EdgeS000G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge10 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (191162774979218964601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P03AtanP0 * (q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (191162774979218964601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (191162774979218964601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P03AtanP0 * (q11EdgeS000G025082P03AtanDown ^ 2)) = q11EdgeS000G025082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03AtanDown ^ 2) 0 q11EdgeS000G025082P03AtanP0 q11EdgeS000G025082P03AtanP1 q11EdgeS000G025082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aca2d11a7eec6fe5 : q11EdgeS000G025082P03AtanP2 = N3.frac (36543206537755504211939706982254491089201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanP2_exact : (q11EdgeS000G025082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P03AtanP2 = N3.frac (36543206537755504211939706982254491089201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aca2d11a7eec6fe5
  have hBridge2 : q11EdgeS000G025082P03AtanP1 = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9fee45864618529
  have hBridge3 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge10 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (191162774979218964601 : Int) * (191162774979218964601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (36543206537755504211939706982254491089201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P03AtanP1 * (q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (36543206537755504211939706982254491089201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36543206537755504211939706982254491089201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (36543206537755504211939706982254491089201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P03AtanP1 * (q11EdgeS000G025082P03AtanDown ^ 2)) = q11EdgeS000G025082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03AtanDown ^ 2) 1 q11EdgeS000G025082P03AtanP1 q11EdgeS000G025082P03AtanP2 q11EdgeS000G025082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_59a1ab3ade4c6dec : q11EdgeS000G025082P03AtanP3 = N3.frac (6985700768396078788024517156379231623572517648623583952373801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanP3_exact : (q11EdgeS000G025082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P03AtanP3 = N3.frac (6985700768396078788024517156379231623572517648623583952373801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_59a1ab3ade4c6dec
  have hBridge2 : q11EdgeS000G025082P03AtanP2 = N3.frac (36543206537755504211939706982254491089201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_aca2d11a7eec6fe5
  have hBridge3 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge10 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36543206537755504211939706982254491089201 : Int) * (191162774979218964601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6985700768396078788024517156379231623572517648623583952373801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P03AtanP2 * (q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (6985700768396078788024517156379231623572517648623583952373801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6985700768396078788024517156379231623572517648623583952373801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6985700768396078788024517156379231623572517648623583952373801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P03AtanP2 * (q11EdgeS000G025082P03AtanDown ^ 2)) = q11EdgeS000G025082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03AtanDown ^ 2) 2 q11EdgeS000G025082P03AtanP2 q11EdgeS000G025082P03AtanP3 q11EdgeS000G025082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f37ed69c00159733 : q11EdgeS000G025082P03AtanP4 = N3.frac (1335405944061056625282543053901832361223278256409478506681644694717246711338818401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanP4_exact : (q11EdgeS000G025082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P03AtanP4 = N3.frac (1335405944061056625282543053901832361223278256409478506681644694717246711338818401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f37ed69c00159733
  have hBridge2 : q11EdgeS000G025082P03AtanP3 = N3.frac (6985700768396078788024517156379231623572517648623583952373801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_59a1ab3ade4c6dec
  have hBridge3 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge10 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6985700768396078788024517156379231623572517648623583952373801 : Int) * (191162774979218964601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1335405944061056625282543053901832361223278256409478506681644694717246711338818401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P03AtanP3 * (q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (1335405944061056625282543053901832361223278256409478506681644694717246711338818401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1335405944061056625282543053901832361223278256409478506681644694717246711338818401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1335405944061056625282543053901832361223278256409478506681644694717246711338818401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P03AtanP3 * (q11EdgeS000G025082P03AtanDown ^ 2)) = q11EdgeS000G025082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03AtanDown ^ 2) 3 q11EdgeS000G025082P03AtanP3 q11EdgeS000G025082P03AtanP4 q11EdgeS000G025082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b98904ac679db879 : q11EdgeS000G025082P03AtanP5 = N3.frac (255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanP5_exact : (q11EdgeS000G025082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P03AtanP5 = N3.frac (255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b98904ac679db879
  have hBridge2 : q11EdgeS000G025082P03AtanP4 = N3.frac (1335405944061056625282543053901832361223278256409478506681644694717246711338818401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f37ed69c00159733
  have hBridge3 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge10 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1335405944061056625282543053901832361223278256409478506681644694717246711338818401 : Int) * (191162774979218964601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P03AtanP4 * (q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P03AtanP4 * (q11EdgeS000G025082P03AtanDown ^ 2)) = q11EdgeS000G025082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03AtanDown ^ 2) 4 q11EdgeS000G025082P03AtanP4 q11EdgeS000G025082P03AtanP5 q11EdgeS000G025082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b9ec3797a9a3976f : q11EdgeS000G025082P03AtanP6 = N3.frac (48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanP6_exact : (q11EdgeS000G025082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P03AtanP6 = N3.frac (48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b9ec3797a9a3976f
  have hBridge2 : q11EdgeS000G025082P03AtanP5 = N3.frac (255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b98904ac679db879
  have hBridge3 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13826162699 : Int) * (13826162699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (191162774979218964601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P03AtanDown ^ 2) = (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanDown) := pow_two q11EdgeS000G025082P03AtanDown
  have hBridge10 : (q11EdgeS000G025082P03AtanDown ^ 2) = N3.frac (191162774979218964601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255279905990455235725578257693508846176368722722852747250846869919695805274692838552074455125986423001 : Int) * (191162774979218964601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P03AtanP5 * (q11EdgeS000G025082P03AtanDown ^ 2)) = N3.frac (48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P03AtanP5 * (q11EdgeS000G025082P03AtanDown ^ 2)) = q11EdgeS000G025082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P03AtanDown ^ 2) 5 q11EdgeS000G025082P03AtanP5 q11EdgeS000G025082P03AtanP6 q11EdgeS000G025082P03AtanP5_exact hBridge19
def q11EdgeS000G025082P03AtanSeries : QI := ⟨((474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Rat) / (45045 * 2 ^ 507)), ((474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G025082P03AtanShifted : QI := ⟨((474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Rat) / (45045 * 2 ^ 507)), ((474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G025082P03AtanPositive : QI := ⟨((556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721 : Rat) / (859165191650390625 * 2 ^ 507)), ((556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G025082P03AtanValue : QI := ⟨((849731164321 : Rat) / 549755813888), ((424865582161 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f1489cb253494d6e : q11EdgeS000G025082P03AtanSeries.lo = N3.frac (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb1530df5ce492ca : q11EdgeS000G025082P03AtanSeries.hi = N3.frac (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanSeries_exact : atser q11EdgeS000G025082P03AtanRatio = q11EdgeS000G025082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P03AtanRatio q11EdgeS000G025082P03AtanDown q11EdgeS000G025082P03AtanUp q11EdgeS000G025082P03AtanH0 q11EdgeS000G025082P03AtanP6 q11EdgeS000G025082P03AtanSeries
    q11EdgeS000G025082P03AtanDown_exact q11EdgeS000G025082P03AtanUp_exact q11EdgeS000G025082P03AtanH0_exact q11EdgeS000G025082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P03AtanDown = N3.frac (13826162699) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G025082P03AtanUp = N3.frac (27652325399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082P03AtanH0 = N3.frac (8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6ccaa6e08ebddaee
  have hBridge7 : q11EdgeS000G025082P03AtanP6 = N3.frac (48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b9ec3797a9a3976f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13826162699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13826162699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13826162699 : Int) * (8735947362473091485596192892217302818884155346336511744866936364014691540243175917642996487985577461865422657370538271997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (120784629563452889889364577942783799636843661451639304988654640274546614061701056261810694040774192753218801703205993677836837639903 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanH0) = N3.frac (120784629563452889889364577942783799636843661451639304988654640274546614061701056261810694040774192753218801703205993677836837639903) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13826162699 : Int) * (48800015225569565611539635810618119299249233033995322856665490147028828555640373473516332051694088076338226913822831187601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (674716950222401999087902436604812869188811764478984731821290523391402015053660977777960574580430940319888257463695116060582817495099 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanP6) = N3.frac (674716950222401999087902436604812869188811764478984731821290523391402015053660977777960574580430940319888257463695116060582817495099) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (674716950222401999087902436604812869188811764478984731821290523391402015053660977777960574580430940319888257463695116060582817495099 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (674716950222401999087902436604812869188811764478984731821290523391402015053660977777960574580430940319888257463695116060582817495099 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanP6) / (13 : Rat)) = N3.frac (674716950222401999087902436604812869188811764478984731821290523391402015053660977777960574580430940319888257463695116060582817495099) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((120784629563452889889364577942783799636843661451639304988654640274546614061701056261810694040774192753218801703205993677836837639903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (674716950222401999087902436604812869188811764478984731821290523391402015053660977777960574580430940319888257463695116060582817495099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanH0) - ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanP6) / (13 : Rat))) = N3.frac (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((120784629563452889889364577942783799636843661451639304988654640274546614061701056261810694040774192753218801703205993677836837639903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (674716950222401999087902436604812869188811764478984731821290523391402015053660977777960574580430940319888257463695116060582817495099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (474563886198501627332715562332941185466641916658094986855628900476850881414331754176808154734285485605321201314411217304320590423997566587394009671404476051 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanH0) + ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanP6) / (13 : Rat))) = N3.frac (474563886198501627332715562332941185466641916658094986855628900476850881414331754176808154734285485605321201314411217304320590423997566587394009671404476051) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27652325399 : Int) * 549755813888 - (13826162699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G025082P03AtanUp - q11EdgeS000G025082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((474563886198501627332715562332941185466641916658094986855628900476850881414331754176808154734285485605321201314411217304320590423997566587394009671404476051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanH0) + ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P03AtanUp - q11EdgeS000G025082P03AtanDown)) = N3.frac (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P03AtanSeries.lo = N3.frac (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1489cb253494d6e
  have hBridge52 : q11EdgeS000G025082P03AtanSeries.hi = N3.frac (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb1530df5ce492ca
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanH0) - ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanP6) / (13 : Rat))) = q11EdgeS000G025082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanH0) + ((q11EdgeS000G025082P03AtanDown * q11EdgeS000G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P03AtanUp - q11EdgeS000G025082P03AtanDown)) = q11EdgeS000G025082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_00b3a22f382d52ac : q11EdgeS000G025082P03AtanShifted.lo = N3.frac (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fba4790f5b893fa3 : q11EdgeS000G025082P03AtanShifted.hi = N3.frac (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanShifted_exact : atanS q11EdgeS000G025082P03AtanReduced = q11EdgeS000G025082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P03AtanReduced q11EdgeS000G025082P03AtanRatio q11EdgeS000G025082P03AtanIndex q11EdgeS000G025082P03AtanSeries q11EdgeS000G025082P03AtanShifted
    q11EdgeS000G025082P03AtanIndex_exact q11EdgeS000G025082P03AtanRatio_exact q11EdgeS000G025082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P03AtanSeries.lo = N3.frac (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1489cb253494d6e
  have hBridge5 : q11EdgeS000G025082P03AtanSeries.hi = N3.frac (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb1530df5ce492ca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P03AtanSeries.lo) = N3.frac (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P03AtanSeries.hi) = N3.frac (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P03AtanShifted.lo = N3.frac (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00b3a22f382d52ac
  have hBridge17 : q11EdgeS000G025082P03AtanShifted.hi = N3.frac (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fba4790f5b893fa3
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P03AtanSeries.lo) = q11EdgeS000G025082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P03AtanSeries.hi) = q11EdgeS000G025082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a7dde70c7e327102 : q11EdgeS000G025082P03AtanPositive.lo = N3.frac (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0264af88aa8ad651 : q11EdgeS000G025082P03AtanPositive.hi = N3.frac (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P03AtanPositive_exact : atanP q11EdgeS000G025082P03AtanMagnitude = q11EdgeS000G025082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P03AtanMagnitude q11EdgeS000G025082P03AtanReduced q11EdgeS000G025082P03AtanShifted q11EdgeS000G025082P03AtanPositive
    q11EdgeS000G025082P03AtanReduced_exact q11EdgeS000G025082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P03AtanMagnitude = N3.frac (2226379238408503670031) (55992644012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (55992644012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55992644012499999999 rfl
  have hInt7 : (1 : Int) * 55992644012500000000 < (2226379238408503670031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170386594396003670030 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P03AtanShifted.lo = N3.frac (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00b3a22f382d52ac
  have hBridge24 : q11EdgeS000G025082P03AtanShifted.hi = N3.frac (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fba4790f5b893fa3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (474563886215667052558421601158940214667817841492377897419147409447853167211002270531194915276072495909580844361395397493818119883021669866748689946260657811 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P03AtanShifted.hi) = N3.frac (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (474563886198501627328039773867899939612962752772423633672150434949011517222810210849705738769963615029319934532568830887903764799774159433094170746163439981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P03AtanShifted.lo) = N3.frac (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P03AtanPositive.lo = N3.frac (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7dde70c7e327102
  have hBridge46 : q11EdgeS000G025082P03AtanPositive.hi = N3.frac (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0264af88aa8ad651
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P03AtanShifted.hi) = q11EdgeS000G025082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P03AtanShifted.lo) = q11EdgeS000G025082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P03AtanValue_exact : atanI q11EdgeS000G025082P03AtanArgument = q11EdgeS000G025082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P03AtanArgument q11EdgeS000G025082P03AtanMagnitude q11EdgeS000G025082P03AtanPositive q11EdgeS000G025082P03AtanValue
    q11EdgeS000G025082P03AtanMagnitude_exact q11EdgeS000G025082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P03AtanArgument = N3.frac (2226379238408503670031) (55992644012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (55992644012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55992644012499999999 rfl
  have hInt7 : (0 : Int) * 55992644012500000000 ≤ (2226379238408503670031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226379238408503670031 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P03AtanPositive.lo = N3.frac (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7dde70c7e327102
  have hBridge10 : q11EdgeS000G025082P03AtanPositive.hi = N3.frac (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0264af88aa8ad651
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699462328642 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110222870063438348879931776664087189790966686939130803857526590689714111882232974340341829875561403243515179427235280294706241724699276748217401163869265742201263275114496 rfl
  have hInt13 : (556411619686389332157268109178710361675297854620752107556862143873083053400905911346584714847179094581477460726086741702104096906765659566008456004836396612027372307913721 : Int) * 1099511627776 < ((1699462328642 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 249762188365960358480283384208957741389694057601908877398027265940877555254116062096955292460425786109174495100415948705806920680352987729534511739605934257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P03AtanPositive.lo) = N3.frac (1699462328642) 1099511627776 := root129_rdn_cert (1699462328642 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699462328644 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110222872140535528034046778422139066368177871473684077051633603483003069919109706039780693051891963271267833752143866228047142931047258442150605738035007210190240871350271 rfl
  have hInt17 : (556411619686716736662516174182066466903666448444220463769219094722917647291882778447759241033090272458676247016569674601037237415848913697492774578704332529867486852899847 : Int) * 1099511627776 ≤ (1699462328644 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249762186288863179326168382450905864812482873067355604203920253147588597217239330397516429284095226081421840775507362772466019474005006035601307165440192789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G025082P03AtanPositive.hi) = N3.frac (1699462328644) 1099511627776 := root129_rup_cert (1699462328644 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P03AtanValue.lo = N3.frac (849731164321) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G025082P03AtanValue.hi = N3.frac (424865582161) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699462328642 : Int) * 549755813888 = (849731164321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P03AtanPositive.lo) = q11EdgeS000G025082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699462328644 : Int) * 274877906944 = (424865582161 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P03AtanPositive.hi) = q11EdgeS000G025082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P03 : EV := ⟨⟨((-751639586663 : Rat) / 1099511627776), ((-751639586657 : Rat) / 1099511627776)⟩, ⟨((634601450839 : Rat) / 1099511627776), ((1269202901683 : Rat) / 2199023255552)⟩, ⟨((849731164321 : Rat) / 549755813888), ((424865582161 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G025082P03AtU_exact : edge q11EdgeS000G025082P03U q11EdgeS000G025082Y = q11EdgeS000G025082P03 := by
  refine q11Edge082_exact q11EdgeS000G025082P03U q11EdgeS000G025082Y q11EdgeS000G025082P03LogArgument q11EdgeS000G025082P03AtanArgument q11EdgeS000G025082P03LogValue q11EdgeS000G025082P03AtanValue q11EdgeS000G025082P03
    q11EdgeS000G025082P03LogArgument_exact q11EdgeS000G025082P03AtanArgument_exact q11EdgeS000G025082P03LogValue_exact q11EdgeS000G025082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P03U = N3.frac (2226379238408503670031) (1250478278626801251250) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (1250478278626801251250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250478278626801251249 rfl
  have hInt18 : (0 : Int) * 1250478278626801251250 ≤ (2226379238408503670031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226379238408503670031 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P03LogValue.lo = N3.frac (634601450839) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G025082P03LogValue.hi = N3.frac (1269202901683) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634601450839 : Int) * (1099511627776 : Int) = (634601450839 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.lo) = N3.frac (634601450839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269202901683 : Int) * (2199023255552 : Int) = (1269202901683 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.hi) = N3.frac (1269202901683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P03AtanValue.lo = N3.frac (849731164321) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G025082P03AtanValue.hi = N3.frac (424865582161) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634601450839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464910176937 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464910176937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250478278626801251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226379238408503670031 : Int) * (-464910176937 : Int) * (1374915407631484713781921054720000 : Int) = (-1035066365657360747519526074275047 : Int) * 1250478278626801251250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1035066365657360747519526074275047) (1374915407631484713781921054720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (849731164321 : Int) * (4296610648848389730568503296 : Int) = (297366841188455589237578125 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P03AtanValue.lo) = N3.frac (297366841188455589237578125) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374915407631484713781921054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1035066365657360747519526074275047 : Int) * 4296610648848389730568503296 + (297366841188455589237578125 : Int) * 1374915407631484713781921054720000) * (1374915407631484713781921054720000 : Int) = (-939908976477054958963501074275047 : Int) * 1374915407631484713781921054720000 * 4296610648848389730568503296 := rfl
  have hBridge57 : ((q11EdgeS000G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P03AtanValue.lo)) = N3.frac (-939908976477054958963501074275047) (1374915407631484713781921054720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269202901683 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929820353869 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929820353869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250478278626801251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749830815262969427563842109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226379238408503670031 : Int) * (-929820353869 : Int) * (2749830815262969427563842109440000 : Int) = (-2070132731303589598847009630199939 : Int) * 1250478278626801251250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2070132731303589598847009630199939) (2749830815262969427563842109440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (424865582161 : Int) * (2148305324424194865284251648 : Int) = (148683420594402771631328125 : Int) * 1000382622901441001 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P03AtanValue.hi) = N3.frac (148683420594402771631328125) (2148305324424194865284251648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749830815262969427563842109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749830815262969427563842109440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2070132731303589598847009630199939 : Int) * 2148305324424194865284251648 + (148683420594402771631328125 : Int) * 2749830815262969427563842109440000) * (2749830815262969427563842109440000 : Int) = (-1879817952942754051158909630199939 : Int) * 2749830815262969427563842109440000 * 2148305324424194865284251648 := rfl
  have hBridge77 : ((q11EdgeS000G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P03AtanValue.hi)) = N3.frac (-1879817952942754051158909630199939) (2749830815262969427563842109440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374915407631484713781921054720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-751639586663 : Int) * 1374915407631484713781921054720000 ≤ (-939908976477054958963501074275047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1158534247474053143756199090454528 rfl
  have hInt80 : (-939908976477054958963501074275047 : Int) * 1099511627776 < ((-751639586663 : Int)+1) * 1374915407631484713781921054720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216381160157431570025721964265471 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P03AtanValue.lo))) = N3.frac (-751639586663) 1099511627776 := root129_rdn_cert (-751639586663 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749830815262969427563842109440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-751639586657 : Int)-1) * 2749830815262969427563842109440000 < (-1879817952942754051158909630199939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1053821973626048299439261625614335 rfl
  have hInt84 : (-1879817952942754051158909630199939 : Int) * 1099511627776 ≤ (-751639586657 : Int) * 2749830815262969427563842109440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1696008841636921128124580483825664 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P03AtanValue.hi))) = N3.frac (-751639586657) 1099511627776 := root129_rup_cert (-751639586657 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P03.g.lo = N3.frac (-751639586663) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-751639586663 : Int) * 1099511627776 = (-751639586663 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P03AtanValue.lo))) = q11EdgeS000G025082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P03.g.hi = N3.frac (-751639586657) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-751639586657 : Int) * 1099511627776 = (-751639586657 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P03AtanValue.hi))) = q11EdgeS000G025082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P03.l.lo = N3.frac (634601450839) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634601450839 : Int) * 1099511627776 = (634601450839 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.lo) = q11EdgeS000G025082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P03.l.hi = N3.frac (1269202901683) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269202901683 : Int) * 2199023255552 = (1269202901683 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P03LogValue.hi) = q11EdgeS000G025082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P03.a.lo = N3.frac (849731164321) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849731164321 : Int) * 549755813888 = (849731164321 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G025082P03AtanValue.lo = q11EdgeS000G025082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P03.a.hi = N3.frac (424865582161) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424865582161 : Int) * 274877906944 = (424865582161 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G025082P03AtanValue.hi = q11EdgeS000G025082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P03_exact : edge (q11EdgeS000G025082X - pinnedEdge 3) q11EdgeS000G025082Y = q11EdgeS000G025082P03 := by
  rw [q11EdgeS000G025082P03U_exact]
  exact q11EdgeS000G025082P03AtU_exact

end Li2Lean.P0.Q11Data
end
