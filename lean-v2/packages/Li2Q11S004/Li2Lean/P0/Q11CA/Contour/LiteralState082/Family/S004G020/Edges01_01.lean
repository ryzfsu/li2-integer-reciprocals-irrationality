/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082P01U : Rat := ((4879538376410487553207 : Rat) / 2878830204854364902500)
def q11EdgeS004G020082P01LogArgument : Rat := ((28776453460054634376656921775001869655984849 : Rat) / 8287663348381824589838969606623834506250000)
def q11EdgeS004G020082P01AtanArgument : Rat := ((4879538376410487553207 : Rat) / 2228577728775000000000)
theorem q11EdgeS004G020082P01U_exact : q11EdgeS004G020082X - pinnedEdge 1 = q11EdgeS004G020082P01U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (12 : Int) * 5757660409708729805000) * (2878830204854364902500 : Int) = (4879538376410487553207 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 1) = N3.frac (4879538376410487553207) (2878830204854364902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P01U = N3.frac (4879538376410487553207) (2878830204854364902500) := rfl
  have hInt9 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4879538376410487553207 : Int) * 2878830204854364902500 = (4879538376410487553207 : Int) * 2878830204854364902500 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 1) = q11EdgeS004G020082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P01LogArgument_exact : q11EdgeS004G020082P01U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P01LogArgument := by
  have hBridge1 : q11EdgeS004G020082P01U = N3.frac (4879538376410487553207) (2878830204854364902500) := rfl
  have hInt2 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4879538376410487553207 : Int) * (4879538376410487553207 : Int) * (8287663348381824589838969606623834506250000 : Int) = (23809894766862696913656296775001869655984849 : Int) * 2878830204854364902500 * 2878830204854364902500 := rfl
  have hBridge6 : (q11EdgeS004G020082P01U * q11EdgeS004G020082P01U) = N3.frac (23809894766862696913656296775001869655984849) (8287663348381824589838969606623834506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01U ^ 2) = (q11EdgeS004G020082P01U * q11EdgeS004G020082P01U) := pow_two q11EdgeS004G020082P01U
  have hBridge8 : (q11EdgeS004G020082P01U ^ 2) = N3.frac (23809894766862696913656296775001869655984849) (8287663348381824589838969606623834506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23809894766862696913656296775001869655984849 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 8287663348381824589838969606623834506250000) * (8287663348381824589838969606623834506250000 : Int) = (28776453460054634376656921775001869655984849 : Int) * 8287663348381824589838969606623834506250000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P01U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (28776453460054634376656921775001869655984849) (8287663348381824589838969606623834506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P01LogArgument = N3.frac (28776453460054634376656921775001869655984849) (8287663348381824589838969606623834506250000) := rfl
  have hInt23 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28776453460054634376656921775001869655984849 : Int) * 8287663348381824589838969606623834506250000 = (28776453460054634376656921775001869655984849 : Int) * 8287663348381824589838969606623834506250000 := rfl
  have hBridge26 : ((q11EdgeS004G020082P01U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P01AtanArgument_exact : q11EdgeS004G020082P01U / q11EdgeS004G020082Y = q11EdgeS004G020082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P01U = N3.frac (4879538376410487553207) (2878830204854364902500) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4879538376410487553207 : Int) * 1151532081941745961 * (2228577728775000000000 : Int) = (4879538376410487553207 : Int) * 2878830204854364902500 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P01U / q11EdgeS004G020082Y) = N3.frac (4879538376410487553207) (2228577728775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P01AtanArgument = N3.frac (4879538376410487553207) (2228577728775000000000) := rfl
  have hInt10 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4879538376410487553207 : Int) * 2228577728775000000000 = (4879538376410487553207 : Int) * 2228577728775000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P01U / q11EdgeS004G020082Y) = q11EdgeS004G020082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P01LogK : Int := 2
def q11EdgeS004G020082P01LogDown : Rat := ((238608005775 : Rat) / 274877906944)
def q11EdgeS004G020082P01LogUp : Rat := ((954432023101 : Rat) / 1099511627776)
def q11EdgeS004G020082P01LogY : Rat := ((-36269901169 : Rat) / 513485912719)
theorem q11EdgeS004G020082P01LogK_exact : logRed q11EdgeS004G020082P01LogArgument = q11EdgeS004G020082P01LogK := by
  have hBridge1 : q11EdgeS004G020082P01LogArgument = N3.frac (28776453460054634376656921775001869655984849) (8287663348381824589838969606623834506250000) := rfl
  have hInt2 : (8287663348381824589838969606623834506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3549693255007157504815342601295416238382351 : Int) * 28776453460054634376656921775001869655984849 + (12325257247584476676947700953505778825042484 : Int) * 8287663348381824589838969606623834506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P01LogArgument.num = (28776453460054634376656921775001869655984849 : Int) ∧ q11EdgeS004G020082P01LogArgument.den = (8287663348381824589838969606623834506250000 : Nat) := N3.canonical hInt2 (-3549693255007157504815342601295416238382351) (12325257247584476676947700953505778825042484) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 28776453460054634376656921775001869655984849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28776453460054634376656921775001869655984849 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28776453460054634376656921775001869655984849 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8287663348381824589838969606623834506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8287663348381824589838969606623834506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8287663348381824589838969606623834506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28776453460054634376656921775001869655984849 : Int) * 1 * (33150653393527298359355878426495338025000000 : Int) = (28776453460054634376656921775001869655984849 : Int) * 8287663348381824589838969606623834506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P01LogArgument / pow2z (2 : Int)) = N3.frac (28776453460054634376656921775001869655984849) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28776453460054634376656921775001869655984849 : Int) * 3 ≤ (4 : Int) * 33150653393527298359355878426495338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46273253193945290307452748380975743132045453 rfl
  have hBridge42 : (q11EdgeS004G020082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt45 : (2 : Int) * 33150653393527298359355878426495338025000000 ≤ (28776453460054634376656921775001869655984849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20028053593109306411259008472014932917954547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28776453460054634376656921775001869655984849 : Int) - (Nat.log2 8287663348381824589838969606623834506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G020082P01LogDown_exact : rdn (q11EdgeS004G020082P01LogArgument / pow2z q11EdgeS004G020082P01LogK) = q11EdgeS004G020082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogArgument = N3.frac (28776453460054634376656921775001869655984849) (8287663348381824589838969606623834506250000) := rfl
  have hInt10 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28776453460054634376656921775001869655984849 : Int) * 1 * (33150653393527298359355878426495338025000000 : Int) = (28776453460054634376656921775001869655984849 : Int) * 8287663348381824589838969606623834506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P01LogArgument / pow2z q11EdgeS004G020082P01LogK) = N3.frac (28776453460054634376656921775001869655984849) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33150653393527298359355878426495338025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (954432023100 : Int) * 33150653393527298359355878426495338025000000 ≤ (28776453460054634376656921775001869655984849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13838619173237298452214816976174086883565824 rfl
  have hInt18 : (28776453460054634376656921775001869655984849 : Int) * 1099511627776 < ((954432023100 : Int)+1) * 33150653393527298359355878426495338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19312034220289999907141061450321251141434175 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P01LogArgument / pow2z q11EdgeS004G020082P01LogK)) = N3.frac (954432023100) 1099511627776 := root129_rdn_cert (954432023100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P01LogDown = N3.frac (238608005775) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (954432023100 : Int) * 274877906944 = (238608005775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P01LogArgument / pow2z q11EdgeS004G020082P01LogK)) = q11EdgeS004G020082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P01LogUp_exact : rup (q11EdgeS004G020082P01LogArgument / pow2z q11EdgeS004G020082P01LogK) = q11EdgeS004G020082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogArgument = N3.frac (28776453460054634376656921775001869655984849) (8287663348381824589838969606623834506250000) := rfl
  have hInt10 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28776453460054634376656921775001869655984849 : Int) * 1 * (33150653393527298359355878426495338025000000 : Int) = (28776453460054634376656921775001869655984849 : Int) * 8287663348381824589838969606623834506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P01LogArgument / pow2z q11EdgeS004G020082P01LogK) = N3.frac (28776453460054634376656921775001869655984849) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (33150653393527298359355878426495338025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((954432023101 : Int)-1) * 33150653393527298359355878426495338025000000 < (28776453460054634376656921775001869655984849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13838619173237298452214816976174086883565823 rfl
  have hInt18 : (28776453460054634376656921775001869655984849 : Int) * 1099511627776 ≤ (954432023101 : Int) * 33150653393527298359355878426495338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19312034220289999907141061450321251141434176 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P01LogArgument / pow2z q11EdgeS004G020082P01LogK)) = N3.frac (954432023101) 1099511627776 := root129_rup_cert (954432023101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P01LogUp = N3.frac (954432023101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (954432023101 : Int) * 1099511627776 = (954432023101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P01LogArgument / pow2z q11EdgeS004G020082P01LogK)) = q11EdgeS004G020082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P01LogY_exact : logCoordinate q11EdgeS004G020082P01LogDown = q11EdgeS004G020082P01LogY := by
  have hBridge1 : q11EdgeS004G020082P01LogDown = N3.frac (238608005775) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((238608005775 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-36269901169 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P01LogDown - (1 : Rat)) = N3.frac (-36269901169) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((238608005775 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (513485912719 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P01LogDown + (1 : Rat)) = N3.frac (513485912719) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-36269901169 : Int) * 274877906944 * (513485912719 : Int) = (-36269901169 : Int) * 274877906944 * (513485912719 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P01LogDown - (1 : Rat)) / (q11EdgeS004G020082P01LogDown + (1 : Rat))) = N3.frac (-36269901169) (513485912719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P01LogDown = ((q11EdgeS004G020082P01LogDown - (1 : Rat)) / (q11EdgeS004G020082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P01LogDown = N3.frac (-36269901169) (513485912719) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt23 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-36269901169 : Int) * 513485912719 = (-36269901169 : Int) * 513485912719 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P01LogDown = q11EdgeS004G020082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P01LogH0 : Rat := ((4422953850258127556899429762759502217684685855283875184239372323132146432465206532990484515326886121347845926974704854508 : Rat) / 4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465)
def q11EdgeS004G020082P01LogH1 : Rat := ((5599033038649295597858079323638745326035278298680768493852809632033000804601393106221260772913763 : Rat) / 16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065)
def q11EdgeS004G020082P01LogH2 : Rat := ((12748392060144668059477266907402045001427973331984298525520215179808293728 : Rat) / 63514727528915800331474241244438602175702441924274883895136792184027994665)
def q11EdgeS004G020082P01LogH3 : Rat := ((6909366230363535466055302438229267848225545046319 : Rat) / 48177844795470376846414481372327412064488413512053)
def q11EdgeS004G020082P01LogH4 : Rat := ((2912185159746790593801620 : Rat) / 26103110473525584111323139)
def q11EdgeS004G020082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P01LogP1 : Rat := ((1315505730809027566561 : Rat) / 263667782560864485972961)
def q11EdgeS004G020082P01LogP2 : Rat := ((1730555327791393699732429392515613285366721 : Rat) / 69520699560563314352690449310717766326823107521)
def q11EdgeS004G020082P01LogP3 : Rat := ((2276555451191673622326155272207942459607704749270090761121816481 : Rat) / 18330368695213795189458655481800462388370113109458840950977429201739681)
def q11EdgeS004G020082P01LogP4 : Rat := ((2994821742547178095278692307714719617261661391486148121864354978173927664111454291841 : Rat) / 4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441)
def q11EdgeS004G020082P01LogP5 : Rat := ((3939705165072290926326522809866440302675831488773412275895300834912946365262072445061656586944903746728801 : Rat) / 1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801)
def q11EdgeS004G020082P01LogP6 : Rat := ((5182704722350524660475786947130390032651896935489058766782260652685744986769581841316403776674187463263698671126103337043223361 : Rat) / 336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761)
theorem q11EdgeS004G020082P01LogH6_exact : hsum (q11EdgeS004G020082P01LogY ^ 2) 6 0 = q11EdgeS004G020082P01LogH6 := by
  have hBridge1 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt2 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge6 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge8 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P01LogH5_exact : hsum (q11EdgeS004G020082P01LogY ^ 2) 5 1 = q11EdgeS004G020082P01LogH5 := by
  have hBridge1 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt2 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge6 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge8 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1315505730809027566561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 263667782560864485972961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH6)) = q11EdgeS004G020082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 5 0 q11EdgeS004G020082P01LogH6 q11EdgeS004G020082P01LogH5 q11EdgeS004G020082P01LogH6_exact hBridge32
theorem q11EdgeS004G020082P01LogH4_exact : hsum (q11EdgeS004G020082P01LogY ^ 2) 4 2 = q11EdgeS004G020082P01LogH4 := by
  have hBridge1 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt2 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge6 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge8 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogH4 = N3.frac (2912185159746790593801620) (26103110473525584111323139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2900345608169509345702571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1315505730809027566561 : Int) * (1 : Int) * (2900345608169509345702571 : Int) = (1315505730809027566561 : Int) * 263667782560864485972961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH5) = N3.frac (1315505730809027566561) (2900345608169509345702571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2900345608169509345702571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26103110473525584111323139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2900345608169509345702571 + (1315505730809027566561 : Int) * 9) * (26103110473525584111323139 : Int) = (2912185159746790593801620 : Int) * 9 * 2900345608169509345702571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH5)) = N3.frac (2912185159746790593801620) (26103110473525584111323139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26103110473525584111323139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26103110473525584111323139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2912185159746790593801620 : Int) * 26103110473525584111323139 = (2912185159746790593801620 : Int) * 26103110473525584111323139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH5)) = q11EdgeS004G020082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 4 1 q11EdgeS004G020082P01LogH5 q11EdgeS004G020082P01LogH4 q11EdgeS004G020082P01LogH5_exact hBridge32
theorem q11EdgeS004G020082P01LogH3_exact : hsum (q11EdgeS004G020082P01LogY ^ 2) 3 3 = q11EdgeS004G020082P01LogH3 := by
  have hBridge1 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt2 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge6 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge8 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogH3 = N3.frac (6909366230363535466055302438229267848225545046319) (48177844795470376846414481372327412064488413512053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P01LogH4 = N3.frac (2912185159746790593801620) (26103110473525584111323139) := rfl
  have hInt19 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26103110473525584111323139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6882549256495768120916354481761058866355487644579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1315505730809027566561 : Int) * (2912185159746790593801620 : Int) * (6882549256495768120916354481761058866355487644579 : Int) = (3830996266823906448421136638315568838579628820 : Int) * 263667782560864485972961 * 26103110473525584111323139 := rfl
  have hBridge23 : ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH4) = N3.frac (3830996266823906448421136638315568838579628820) (6882549256495768120916354481761058866355487644579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6882549256495768120916354481761058866355487644579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48177844795470376846414481372327412064488413512053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6882549256495768120916354481761058866355487644579 + (3830996266823906448421136638315568838579628820 : Int) * 7) * (48177844795470376846414481372327412064488413512053 : Int) = (6909366230363535466055302438229267848225545046319 : Int) * 7 * 6882549256495768120916354481761058866355487644579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH4)) = N3.frac (6909366230363535466055302438229267848225545046319) (48177844795470376846414481372327412064488413512053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48177844795470376846414481372327412064488413512053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48177844795470376846414481372327412064488413512053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6909366230363535466055302438229267848225545046319 : Int) * 48177844795470376846414481372327412064488413512053 = (6909366230363535466055302438229267848225545046319 : Int) * 48177844795470376846414481372327412064488413512053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH4)) = q11EdgeS004G020082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 3 2 q11EdgeS004G020082P01LogH4 q11EdgeS004G020082P01LogH3 q11EdgeS004G020082P01LogH4_exact hBridge32
theorem q11EdgeS004G020082P01LogH2_exact : hsum (q11EdgeS004G020082P01LogY ^ 2) 2 4 = q11EdgeS004G020082P01LogH2 := by
  have hBridge1 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt2 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge6 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge8 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogH2 = N3.frac (12748392060144668059477266907402045001427973331984298525520215179808293728) (63514727528915800331474241244438602175702441924274883895136792184027994665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P01LogH3 = N3.frac (6909366230363535466055302438229267848225545046319) (48177844795470376846414481372327412064488413512053) := rfl
  have hInt19 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48177844795470376846414481372327412064488413512053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12702945505783160066294848248887720435140488384854976779027358436805598933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1315505730809027566561 : Int) * (6909366230363535466055302438229267848225545046319 : Int) * (12702945505783160066294848248887720435140488384854976779027358436805598933 : Int) = (9089310872301598636483731702864913257496989425864349298571348600538959 : Int) * 263667782560864485972961 * 48177844795470376846414481372327412064488413512053 := rfl
  have hBridge23 : ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH3) = N3.frac (9089310872301598636483731702864913257496989425864349298571348600538959) (12702945505783160066294848248887720435140488384854976779027358436805598933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12702945505783160066294848248887720435140488384854976779027358436805598933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63514727528915800331474241244438602175702441924274883895136792184027994665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12702945505783160066294848248887720435140488384854976779027358436805598933 + (9089310872301598636483731702864913257496989425864349298571348600538959 : Int) * 5) * (63514727528915800331474241244438602175702441924274883895136792184027994665 : Int) = (12748392060144668059477266907402045001427973331984298525520215179808293728 : Int) * 5 * 12702945505783160066294848248887720435140488384854976779027358436805598933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH3)) = N3.frac (12748392060144668059477266907402045001427973331984298525520215179808293728) (63514727528915800331474241244438602175702441924274883895136792184027994665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63514727528915800331474241244438602175702441924274883895136792184027994665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63514727528915800331474241244438602175702441924274883895136792184027994665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12748392060144668059477266907402045001427973331984298525520215179808293728 : Int) * 63514727528915800331474241244438602175702441924274883895136792184027994665 = (12748392060144668059477266907402045001427973331984298525520215179808293728 : Int) * 63514727528915800331474241244438602175702441924274883895136792184027994665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH3)) = q11EdgeS004G020082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 2 3 q11EdgeS004G020082P01LogH3 q11EdgeS004G020082P01LogH2 q11EdgeS004G020082P01LogH3_exact hBridge32
theorem q11EdgeS004G020082P01LogH1_exact : hsum (q11EdgeS004G020082P01LogY ^ 2) 1 5 = q11EdgeS004G020082P01LogH1 := by
  have hBridge1 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt2 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge6 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge8 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogH1 = N3.frac (5599033038649295597858079323638745326035278298680768493852809632033000804601393106221260772913763) (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P01LogH2 = N3.frac (12748392060144668059477266907402045001427973331984298525520215179808293728) (63514727528915800331474241244438602175702441924274883895136792184027994665) := rfl
  have hInt19 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63514727528915800331474241244438602175702441924274883895136792184027994665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1315505730809027566561 : Int) * (12748392060144668059477266907402045001427973331984298525520215179808293728 : Int) * (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 : Int) = (16770582813720616067174739775204764872890927686492824015241654325432990744240458377249358829408 : Int) * 263667782560864485972961 * 63514727528915800331474241244438602175702441924274883895136792184027994665 := rfl
  have hBridge23 : ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH2) = N3.frac (16770582813720616067174739775204764872890927686492824015241654325432990744240458377249358829408) (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 + (16770582813720616067174739775204764872890927686492824015241654325432990744240458377249358829408 : Int) * 3) * (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 : Int) = (5599033038649295597858079323638745326035278298680768493852809632033000804601393106221260772913763 : Int) * 3 * 16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH2)) = N3.frac (5599033038649295597858079323638745326035278298680768493852809632033000804601393106221260772913763) (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5599033038649295597858079323638745326035278298680768493852809632033000804601393106221260772913763 : Int) * 16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 = (5599033038649295597858079323638745326035278298680768493852809632033000804601393106221260772913763 : Int) * 16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH2)) = q11EdgeS004G020082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 1 4 q11EdgeS004G020082P01LogH2 q11EdgeS004G020082P01LogH1 q11EdgeS004G020082P01LogH2_exact hBridge32
theorem q11EdgeS004G020082P01LogH0_exact : hsum (q11EdgeS004G020082P01LogY ^ 2) 0 6 = q11EdgeS004G020082P01LogH0 := by
  have hBridge1 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt2 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge6 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge8 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P01LogH0 = N3.frac (4422953850258127556899429762759502217684685855283875184239372323132146432465206532990484515326886121347845926974704854508) (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P01LogH1 = N3.frac (5599033038649295597858079323638745326035278298680768493852809632033000804601393106221260772913763) (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065) := rfl
  have hInt19 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1315505730809027566561 : Int) * (5599033038649295597858079323638745326035278298680768493852809632033000804601393106221260772913763 : Int) * (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 : Int) = (7365560049332231893799160156873185485446889679036736154486955118689739771464183473409787310909031615513817701395479043 : Int) * 263667782560864485972961 * 16746787367506724945372713751590621683487162112982827009512703933122703441571457943532034242253065 := rfl
  have hBridge23 : ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH1) = N3.frac (7365560049332231893799160156873185485446889679036736154486955118689739771464183473409787310909031615513817701395479043) (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 + (7365560049332231893799160156873185485446889679036736154486955118689739771464183473409787310909031615513817701395479043 : Int) * 1) * (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 : Int) = (4422953850258127556899429762759502217684685855283875184239372323132146432465206532990484515326886121347845926974704854508 : Int) * 1 * 4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH1)) = N3.frac (4422953850258127556899429762759502217684685855283875184239372323132146432465206532990484515326886121347845926974704854508) (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4422953850258127556899429762759502217684685855283875184239372323132146432465206532990484515326886121347845926974704854508 : Int) * 4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 = (4422953850258127556899429762759502217684685855283875184239372323132146432465206532990484515326886121347845926974704854508 : Int) * 4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P01LogY ^ 2) * q11EdgeS004G020082P01LogH1)) = q11EdgeS004G020082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 0 5 q11EdgeS004G020082P01LogH1 q11EdgeS004G020082P01LogH0 q11EdgeS004G020082P01LogH1_exact hBridge32
theorem q11EdgeS004G020082P01LogP0_exact : (q11EdgeS004G020082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P01LogP0 := by
  have hBridge1 : q11EdgeS004G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P01LogP1_exact : (q11EdgeS004G020082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P01LogP1 := by
  have hBridge1 : q11EdgeS004G020082P01LogP1 = N3.frac (1315505730809027566561) (263667782560864485972961) := rfl
  have hBridge2 : q11EdgeS004G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt4 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge8 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge10 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1315505730809027566561 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 1 * 263667782560864485972961 := rfl
  have hBridge15 : (q11EdgeS004G020082P01LogP0 * (q11EdgeS004G020082P01LogY ^ 2)) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1315505730809027566561 : Int) * 263667782560864485972961 = (1315505730809027566561 : Int) * 263667782560864485972961 := rfl
  have hBridge19 : (q11EdgeS004G020082P01LogP0 * (q11EdgeS004G020082P01LogY ^ 2)) = q11EdgeS004G020082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 0 q11EdgeS004G020082P01LogP0 q11EdgeS004G020082P01LogP1 q11EdgeS004G020082P01LogP0_exact hBridge19
theorem q11EdgeS004G020082P01LogP2_exact : (q11EdgeS004G020082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P01LogP2 := by
  have hBridge1 : q11EdgeS004G020082P01LogP2 = N3.frac (1730555327791393699732429392515613285366721) (69520699560563314352690449310717766326823107521) := rfl
  have hBridge2 : q11EdgeS004G020082P01LogP1 = N3.frac (1315505730809027566561) (263667782560864485972961) := rfl
  have hBridge3 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt4 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge8 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge10 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge9.trans hBridge8
  have hInt11 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69520699560563314352690449310717766326823107521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1315505730809027566561 : Int) * (1315505730809027566561 : Int) * (69520699560563314352690449310717766326823107521 : Int) = (1730555327791393699732429392515613285366721 : Int) * 263667782560864485972961 * 263667782560864485972961 := rfl
  have hBridge15 : (q11EdgeS004G020082P01LogP1 * (q11EdgeS004G020082P01LogY ^ 2)) = N3.frac (1730555327791393699732429392515613285366721) (69520699560563314352690449310717766326823107521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69520699560563314352690449310717766326823107521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69520699560563314352690449310717766326823107521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1730555327791393699732429392515613285366721 : Int) * 69520699560563314352690449310717766326823107521 = (1730555327791393699732429392515613285366721 : Int) * 69520699560563314352690449310717766326823107521 := rfl
  have hBridge19 : (q11EdgeS004G020082P01LogP1 * (q11EdgeS004G020082P01LogY ^ 2)) = q11EdgeS004G020082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 1 q11EdgeS004G020082P01LogP1 q11EdgeS004G020082P01LogP2 q11EdgeS004G020082P01LogP1_exact hBridge19
theorem q11EdgeS004G020082P01LogP3_exact : (q11EdgeS004G020082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P01LogP3 := by
  have hBridge1 : q11EdgeS004G020082P01LogP3 = N3.frac (2276555451191673622326155272207942459607704749270090761121816481) (18330368695213795189458655481800462388370113109458840950977429201739681) := rfl
  have hBridge2 : q11EdgeS004G020082P01LogP2 = N3.frac (1730555327791393699732429392515613285366721) (69520699560563314352690449310717766326823107521) := rfl
  have hBridge3 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt4 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge8 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge10 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge9.trans hBridge8
  have hInt11 : (69520699560563314352690449310717766326823107521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18330368695213795189458655481800462388370113109458840950977429201739681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1730555327791393699732429392515613285366721 : Int) * (1315505730809027566561 : Int) * (18330368695213795189458655481800462388370113109458840950977429201739681 : Int) = (2276555451191673622326155272207942459607704749270090761121816481 : Int) * 69520699560563314352690449310717766326823107521 * 263667782560864485972961 := rfl
  have hBridge15 : (q11EdgeS004G020082P01LogP2 * (q11EdgeS004G020082P01LogY ^ 2)) = N3.frac (2276555451191673622326155272207942459607704749270090761121816481) (18330368695213795189458655481800462388370113109458840950977429201739681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18330368695213795189458655481800462388370113109458840950977429201739681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18330368695213795189458655481800462388370113109458840950977429201739681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2276555451191673622326155272207942459607704749270090761121816481 : Int) * 18330368695213795189458655481800462388370113109458840950977429201739681 = (2276555451191673622326155272207942459607704749270090761121816481 : Int) * 18330368695213795189458655481800462388370113109458840950977429201739681 := rfl
  have hBridge19 : (q11EdgeS004G020082P01LogP2 * (q11EdgeS004G020082P01LogY ^ 2)) = q11EdgeS004G020082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 2 q11EdgeS004G020082P01LogP2 q11EdgeS004G020082P01LogP3 q11EdgeS004G020082P01LogP2_exact hBridge19
theorem q11EdgeS004G020082P01LogP4_exact : (q11EdgeS004G020082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P01LogP4 := by
  have hBridge1 : q11EdgeS004G020082P01LogP4 = N3.frac (2994821742547178095278692307714719617261661391486148121864354978173927664111454291841) (4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441) := rfl
  have hBridge2 : q11EdgeS004G020082P01LogP3 = N3.frac (2276555451191673622326155272207942459607704749270090761121816481) (18330368695213795189458655481800462388370113109458840950977429201739681) := rfl
  have hBridge3 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt4 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge8 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge10 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge9.trans hBridge8
  have hInt11 : (18330368695213795189458655481800462388370113109458840950977429201739681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2276555451191673622326155272207942459607704749270090761121816481 : Int) * (1315505730809027566561 : Int) * (4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441 : Int) = (2994821742547178095278692307714719617261661391486148121864354978173927664111454291841 : Int) * 18330368695213795189458655481800462388370113109458840950977429201739681 * 263667782560864485972961 := rfl
  have hBridge15 : (q11EdgeS004G020082P01LogP3 * (q11EdgeS004G020082P01LogY ^ 2)) = N3.frac (2994821742547178095278692307714719617261661391486148121864354978173927664111454291841) (4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2994821742547178095278692307714719617261661391486148121864354978173927664111454291841 : Int) * 4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441 = (2994821742547178095278692307714719617261661391486148121864354978173927664111454291841 : Int) * 4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441 := rfl
  have hBridge19 : (q11EdgeS004G020082P01LogP3 * (q11EdgeS004G020082P01LogY ^ 2)) = q11EdgeS004G020082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 3 q11EdgeS004G020082P01LogP3 q11EdgeS004G020082P01LogP4 q11EdgeS004G020082P01LogP3_exact hBridge19
theorem q11EdgeS004G020082P01LogP5_exact : (q11EdgeS004G020082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P01LogP5 := by
  have hBridge1 : q11EdgeS004G020082P01LogP5 = N3.frac (3939705165072290926326522809866440302675831488773412275895300834912946365262072445061656586944903746728801) (1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801) := rfl
  have hBridge2 : q11EdgeS004G020082P01LogP4 = N3.frac (2994821742547178095278692307714719617261661391486148121864354978173927664111454291841) (4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441) := rfl
  have hBridge3 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt4 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge8 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge10 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge9.trans hBridge8
  have hInt11 : (4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2994821742547178095278692307714719617261661391486148121864354978173927664111454291841 : Int) * (1315505730809027566561 : Int) * (1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801 : Int) = (3939705165072290926326522809866440302675831488773412275895300834912946365262072445061656586944903746728801 : Int) * 4833127667390108209342774531483584901439296425103268978214344569443781657019179781683126765441 * 263667782560864485972961 := rfl
  have hBridge15 : (q11EdgeS004G020082P01LogP4 * (q11EdgeS004G020082P01LogY ^ 2)) = N3.frac (3939705165072290926326522809866440302675831488773412275895300834912946365262072445061656586944903746728801) (1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3939705165072290926326522809866440302675831488773412275895300834912946365262072445061656586944903746728801 : Int) * 1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801 = (3939705165072290926326522809866440302675831488773412275895300834912946365262072445061656586944903746728801 : Int) * 1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801 := rfl
  have hBridge19 : (q11EdgeS004G020082P01LogP4 * (q11EdgeS004G020082P01LogY ^ 2)) = q11EdgeS004G020082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 4 q11EdgeS004G020082P01LogP4 q11EdgeS004G020082P01LogP5 q11EdgeS004G020082P01LogP4_exact hBridge19
theorem q11EdgeS004G020082P01LogP6_exact : (q11EdgeS004G020082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P01LogP6 := by
  have hBridge1 : q11EdgeS004G020082P01LogP6 = N3.frac (5182704722350524660475786947130390032651896935489058766782260652685744986769581841316403776674187463263698671126103337043223361) (336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761) := rfl
  have hBridge2 : q11EdgeS004G020082P01LogP5 = N3.frac (3939705165072290926326522809866440302675831488773412275895300834912946365262072445061656586944903746728801) (1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801) := rfl
  have hBridge3 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hInt4 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge8 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge10 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge9.trans hBridge8
  have hInt11 : (1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3939705165072290926326522809866440302675831488773412275895300834912946365262072445061656586944903746728801 : Int) * (1315505730809027566561 : Int) * (336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761 : Int) = (5182704722350524660475786947130390032651896935489058766782260652685744986769581841316403776674187463263698671126103337043223361 : Int) * 1274340054894313225109850101761220499913200278673835049952347869556553158064572106642734409239820227916978963715240801 * 263667782560864485972961 := rfl
  have hBridge15 : (q11EdgeS004G020082P01LogP5 * (q11EdgeS004G020082P01LogY ^ 2)) = N3.frac (5182704722350524660475786947130390032651896935489058766782260652685744986769581841316403776674187463263698671126103337043223361) (336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5182704722350524660475786947130390032651896935489058766782260652685744986769581841316403776674187463263698671126103337043223361 : Int) * 336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761 = (5182704722350524660475786947130390032651896935489058766782260652685744986769581841316403776674187463263698671126103337043223361 : Int) * 336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761 := rfl
  have hBridge19 : (q11EdgeS004G020082P01LogP5 * (q11EdgeS004G020082P01LogY ^ 2)) = q11EdgeS004G020082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01LogY ^ 2) 5 q11EdgeS004G020082P01LogP5 q11EdgeS004G020082P01LogP6 q11EdgeS004G020082P01LogP5_exact hBridge19
def q11EdgeS004G020082P01LogPositive : QI := ⟨((1368660418345 : Rat) / 1099511627776), ((1368660418347 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082P01LogPositive_exact : logPos q11EdgeS004G020082P01LogArgument q11EdgeS004G020082P01LogK = q11EdgeS004G020082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P01LogArgument q11EdgeS004G020082P01LogK q11EdgeS004G020082P01LogDown q11EdgeS004G020082P01LogUp q11EdgeS004G020082P01LogY q11EdgeS004G020082P01LogH0 q11EdgeS004G020082P01LogP6 q11EdgeS004G020082P01LogPositive
    q11EdgeS004G020082P01LogDown_exact q11EdgeS004G020082P01LogUp_exact q11EdgeS004G020082P01LogY_exact q11EdgeS004G020082P01LogH0_exact q11EdgeS004G020082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P01LogDown = N3.frac (238608005775) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G020082P01LogUp = N3.frac (954432023101) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P01LogY = N3.frac (-36269901169) (513485912719) := rfl
  have hBridge7 : q11EdgeS004G020082P01LogH0 = N3.frac (4422953850258127556899429762759502217684685855283875184239372323132146432465206532990484515326886121347845926974704854508) (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465) := rfl
  have hBridge8 : q11EdgeS004G020082P01LogP6 = N3.frac (5182704722350524660475786947130390032651896935489058766782260652685744986769581841316403776674187463263698671126103337043223361) (336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (238608005775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238608005774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (513485912719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513485912718 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-36269901169 : Int) * 1 < (0 : Int) * 513485912719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36269901168 rfl
  have hBridge16 : q11EdgeS004G020082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G020082P01LogY) = N3.frac (36269901169) (513485912719) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-36269901169) (513485912719))
  have hInt18 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-36269901169 : Int) * (4422953850258127556899429762759502217684685855283875184239372323132146432465206532990484515326886121347845926974704854508 : Int) * (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 : Int) = (-160420099023910311627737741567744262151059879975958389371693700598596883632348973982738011388331025349804112842411736235949684119852 : Int) * 513485912719 * 4415588290208795325005630602602629032199238965604838448084885368013456692693742349517074728015977089732332109273309375465 := rfl
  have hBridge22 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0) = N3.frac (-160420099023910311627737741567744262151059879975958389371693700598596883632348973982738011388331025349804112842411736235949684119852) (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-160420099023910311627737741567744262151059879975958389371693700598596883632348973982738011388331025349804112842411736235949684119852 : Int) * (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 : Int) = (-320840198047820623255475483135488524302119759951916778743387401197193767264697947965476022776662050699608225684823472471899368239704 : Int) * 1 * 2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) = N3.frac (-320840198047820623255475483135488524302119759951916778743387401197193767264697947965476022776662050699608225684823472471899368239704) (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172532507513562394319935065911902816237609363748091270487820123710748158173039530052665670599894602561864609601891991941124381951097791603650774347918159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36269901169 : Int) * (5182704722350524660475786947130390032651896935489058766782260652685744986769581841316403776674187463263698671126103337043223361 : Int) * (172532507513562394319935065911902816237609363748091270487820123710748158173039530052665670599894602561864609601891991941124381951097791603650774347918159 : Int) = (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009 : Int) * 513485912719 * 336002416502473892321034773263806338392654103514670466871099003063647781188350841022180596660550160454896850675079779609887370019196889981761 := rfl
  have hBridge32 : ((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) = N3.frac (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009) (172532507513562394319935065911902816237609363748091270487820123710748158173039530052665670599894602561864609601891991941124381951097791603650774347918159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (513485912719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-36269901169 : Int) * (-36269901169 : Int) * (263667782560864485972961 : Int) = (1315505730809027566561 : Int) * 513485912719 * 513485912719 := rfl
  have hBridge37 : (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) = N3.frac (1315505730809027566561) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G020082P01LogY ^ 2) = (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogY) := pow_two q11EdgeS004G020082P01LogY
  have hBridge39 : (q11EdgeS004G020082P01LogY ^ 2) = N3.frac (1315505730809027566561) (263667782560864485972961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 263667782560864485972961 - (1315505730809027566561 : Int) * 1) * (263667782560864485972961 : Int) = (262352276830055458406400 : Int) * 1 * 263667782560864485972961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2)) = N3.frac (262352276830055458406400) (263667782560864485972961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (172532507513562394319935065911902816237609363748091270487820123710748158173039530052665670599894602561864609601891991941124381951097791603650774347918159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (263667782560864485972961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (171671698884686584426744405264732765462666839947079833619444759896010883312483555998814567551529524823960670263962516816185464894175447608156814416281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (262352276830055458406400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009 : Int) * 263667782560864485972961 * (171671698884686584426744405264732765462666839947079833619444759896010883312483555998814567551529524823960670263962516816185464894175447608156814416281600 : Int) = (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009 : Int) * 172532507513562394319935065911902816237609363748091270487820123710748158173039530052665670599894602561864609601891991941124381951097791603650774347918159 * (262352276830055458406400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))) = N3.frac (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009) (171671698884686584426744405264732765462666839947079833619444759896010883312483555998814567551529524823960670263962516816185464894175447608156814416281600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (171671698884686584426744405264732765462666839947079833619444759896010883312483555998814567551529524823960670263962516816185464894175447608156814416281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009 : Int) * (85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800 : Int) = (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009 : Int) * 1 * 171671698884686584426744405264732765462666839947079833619444759896010883312483555998814567551529524823960670263962516816185464894175447608156814416281600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2)))) = N3.frac (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009) (85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G020082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G020082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G020082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((954432023101 : Int) * 274877906944 - (238608005775 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G020082P01LogUp - q11EdgeS004G020082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (954432023100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (238608005775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (954432023100 : Int) = (1 : Int) * 1099511627776 * (238608005775 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G020082P01LogUp - q11EdgeS004G020082P01LogDown) / q11EdgeS004G020082P01LogDown) = N3.frac (1) (954432023100) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-320840198047820623255475483135488524302119759951916778743387401197193767264697947965476022776662050699608225684823472471899368239704 : Int) * 85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800 - (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009 : Int) * 2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335) * (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) = (-2805771881881765256385991396199470790036446107650698718648026355051897861529732928121108478870908194392339226092061517079717339791973197998046482159004599 : Int) * 2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 * 85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) = N3.frac (-2805771881881765256385991396199470790036446107650698718648026355051897861529732928121108478870908194392339226092061517079717339791973197998046482159004599) (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G020082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2805771881881765256385991396199470790036446107650698718648026355051897861529732928121108478870908194392339226092061517079717339791973197998046482159004599 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800) * (378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 : Int) = (470767694604283644010460542726404549287218230723005839689534061956885525500507418726133387269853467295490101286229588420629628203357011397974279973791063728701297765989 : Int) * 19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) + ((q11EdgeS004G020082P01LogK : Rat) * L2.lo)) = N3.frac (470767694604283644010460542726404549287218230723005839689534061956885525500507418726133387269853467295490101286229588420629628203357011397974279973791063728701297765989) (378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-320840198047820623255475483135488524302119759951916778743387401197193767264697947965476022776662050699608225684823472471899368239704 : Int) * 85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800 + (187976188067763114810754073089919474640706984830562130152025614015309405085269945960003005838471126805953168987140401970638807984662009009 : Int) * 2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335) * (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) = (-2805771881881678411387104089640428221654678564853414712021034635347767625696057855175959084155874673003641852431477166715645280926262762868757568310842441 : Int) * 2267342383389191918541976473791568945467793860110789918397410860782878017722025389081598625590212675935799916534635708486305390039335 * 85835849442343292213372202632366382731333419973539916809722379948005441656241777999407283775764762411980335131981258408092732447087723804078407208140800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) = N3.frac (-2805771881881678411387104089640428221654678564853414712021034635347767625696057855175959084155874673003641852431477166715645280926262762868757568310842441) (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (954432023100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2805771881881678411387104089640428221654678564853414712021034635347767625696057855175959084155874673003641852431477166715645280926262762868757568310842441 : Int) * 954432023100 + (1 : Int) * 19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800) * (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) = (-2805771881860903667098056040723083613743988026738612830313417693190448397156030825751162481563902104316050359864375498796464928885254824065370969956521033 : Int) * 19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 * 954432023100 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) + ((q11EdgeS004G020082P01LogUp - q11EdgeS004G020082P01LogDown) / q11EdgeS004G020082P01LogDown)) = N3.frac (-2805771881860903667098056040723083613743988026738612830313417693190448397156030825751162481563902104316050359864375498796464928885254824065370969956521033) (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G020082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2805771881860903667098056040723083613743988026738612830313417693190448397156030825751162481563902104316050359864375498796464928885254824065370969956521033 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800) * (378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 : Int) = (470767694604681547249283317955262539119047989148303370000288546169555373102203315674107106129567780640674714158011687925435905015675693407045903863581371620499016274331 : Int) * 19828081221181300501288978808076634410938020013887720783045869767989257022591850717863082552201660117167457415487670692269421195277264198742112065080524800 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) + ((q11EdgeS004G020082P01LogUp - q11EdgeS004G020082P01LogDown) / q11EdgeS004G020082P01LogDown)) + ((q11EdgeS004G020082P01LogK : Rat) * L2.hi)) = N3.frac (470767694604681547249283317955262539119047989148303370000288546169555373102203315674107106129567780640674714158011687925435905015675693407045903863581371620499016274331) (378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1368660418345 : Int) * 378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 ≤ (470767694604283644010460542726404549287218230723005839689534061956885525500507418726133387269853467295490101286229588420629628203357011397974279973791063728701297765989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242797070059936259070365756624321277148462416004819123158336108476790518836765164129107356987431458843861520075031603217203322181471253126944852946915957166237720510464 rfl
  have hInt115 : (470767694604283644010460542726404549287218230723005839689534061956885525500507418726133387269853467295490101286229588420629628203357011397974279973791063728701297765989 : Int) * 1099511627776 < ((1368660418345 : Int)+1) * 378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135393566025217330202876789611271267615827821686825941825906707837701840755517144790095114787655137018860064540440631361299737115656741386416354349084042833762279489535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) + ((q11EdgeS004G020082P01LogK : Rat) * L2.lo))) = N3.frac (1368660418345) 1099511627776 := root129_rdn_cert (1368660418345 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1368660418347 : Int)-1) * 378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 < (470767694604681547249283317955262539119047989148303370000288546169555373102203315674107106129567780640674714158011687925435905015675693407045903863581371620499016274331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302105671790154739660542539927122915099910227403536113538011191576803510651416863522580141702398332862678139967912322093258767533610440248573903069644313196392775417855 rfl
  have hInt119 : (470767694604681547249283317955262539119047989148303370000288546169555373102203315674107106129567780640674714158011687925435905015675693407045903863581371620499016274331 : Int) * 1099511627776 ≤ (1368660418347 : Int) * 378190636085153589273242546235592544764290237691645064984242816314492359592282308919202471775086595862721584615472234578503059297127994513361207296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76084964294998849612700006308469629664380010288108951446231624737688848940865445396622330072688263000043444647559912485244291763517554264787304226355686803607224582144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) + ((q11EdgeS004G020082P01LogUp - q11EdgeS004G020082P01LogDown) / q11EdgeS004G020082P01LogDown)) + ((q11EdgeS004G020082P01LogK : Rat) * L2.hi))) = N3.frac (1368660418347) 1099511627776 := root129_rup_cert (1368660418347 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G020082P01LogPositive.lo = N3.frac (1368660418345) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G020082P01LogPositive.hi = N3.frac (1368660418347) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1368660418345 : Int) * 1099511627776 = (1368660418345 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) + ((q11EdgeS004G020082P01LogK : Rat) * L2.lo))) = q11EdgeS004G020082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1368660418347 : Int) * 1099511627776 = (1368660418347 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G020082P01LogY * q11EdgeS004G020082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G020082P01LogY) * q11EdgeS004G020082P01LogP6) / ((1 : Rat) - (q11EdgeS004G020082P01LogY ^ 2))))) + ((q11EdgeS004G020082P01LogUp - q11EdgeS004G020082P01LogDown) / q11EdgeS004G020082P01LogDown)) + ((q11EdgeS004G020082P01LogK : Rat) * L2.hi))) = q11EdgeS004G020082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G020082P01LogValue : QI := ⟨((1368660418345 : Rat) / 1099511627776), ((1368660418347 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082P01LogValue_exact : logI q11EdgeS004G020082P01LogArgument = q11EdgeS004G020082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P01LogArgument q11EdgeS004G020082P01LogK q11EdgeS004G020082P01LogPositive q11EdgeS004G020082P01LogValue q11EdgeS004G020082P01LogK_exact q11EdgeS004G020082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P01LogArgument = N3.frac (28776453460054634376656921775001869655984849) (8287663348381824589838969606623834506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8287663348381824589838969606623834506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8287663348381824589838969606623834506249999 rfl
  have hInt7 : (0 : Int) * 8287663348381824589838969606623834506250000 < (28776453460054634376656921775001869655984849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28776453460054634376656921775001869655984848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P01LogPositive.lo = N3.frac (1368660418345) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G020082P01LogPositive.hi = N3.frac (1368660418347) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G020082P01LogValue.lo = N3.frac (1368660418345) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G020082P01LogValue.hi = N3.frac (1368660418347) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1368660418345 : Int) * 1099511627776 = (1368660418345 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G020082P01LogPositive.lo = q11EdgeS004G020082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1368660418347 : Int) * 1099511627776 = (1368660418347 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G020082P01LogPositive.hi = q11EdgeS004G020082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P01AtanMagnitude : Rat := ((4879538376410487553207 : Rat) / 2228577728775000000000)
def q11EdgeS004G020082P01AtanReduced : Rat := ((2228577728775000000000 : Rat) / 4879538376410487553207)
def q11EdgeS004G020082P01AtanRatio : Rat := ((-422382918860487553207 : Rat) / 11987654481595975106414)
def q11EdgeS004G020082P01AtanDown : Rat := ((-38741100803 : Rat) / 1099511627776)
def q11EdgeS004G020082P01AtanUp : Rat := ((-19370550401 : Rat) / 549755813888)
def q11EdgeS004G020082P01AtanIndex : Nat := 2
theorem q11EdgeS004G020082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P01AtanArgument = q11EdgeS004G020082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P01AtanArgument = N3.frac (4879538376410487553207) (2228577728775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2228577728775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228577728774999999999 rfl
  have hInt5 : (0 : Int) * 2228577728775000000000 ≤ (4879538376410487553207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4879538376410487553207 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P01AtanMagnitude = N3.frac (4879538376410487553207) (2228577728775000000000) := rfl
  have hInt8 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4879538376410487553207 : Int) * 2228577728775000000000 = (4879538376410487553207 : Int) * 2228577728775000000000 := rfl
  have hBridge11 : q11EdgeS004G020082P01AtanArgument = q11EdgeS004G020082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P01AtanMagnitude = q11EdgeS004G020082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P01AtanMagnitude = N3.frac (4879538376410487553207) (2228577728775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2228577728775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228577728774999999999 rfl
  have hInt5 : (1 : Int) * 2228577728775000000000 < (4879538376410487553207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2650960647635487553206 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2228577728775000000000 * (4879538376410487553207 : Int) = (2228577728775000000000 : Int) * 1 * (4879538376410487553207 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P01AtanMagnitude) = N3.frac (2228577728775000000000) (4879538376410487553207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P01AtanReduced = N3.frac (2228577728775000000000) (4879538376410487553207) := rfl
  have hInt14 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228577728775000000000 : Int) * 4879538376410487553207 = (2228577728775000000000 : Int) * 4879538376410487553207 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P01AtanMagnitude) = q11EdgeS004G020082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P01AtanIndex_exact : atIdx q11EdgeS004G020082P01AtanReduced = q11EdgeS004G020082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P01AtanReduced = N3.frac (2228577728775000000000) (4879538376410487553207) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4879538376410487553207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4879538376410487553206 rfl
  have hInt12 : (1 : Int) * 4879538376410487553207 ≤ (2228577728775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12949083453789512446793 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4879538376410487553207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4879538376410487553206 rfl
  have hInt24 : (3 : Int) * 4879538376410487553207 ≤ (2228577728775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3190006700968537340379 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4879538376410487553207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4879538376410487553206 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2228577728775000000000 : Int) * 8 < (5 : Int) * 4879538376410487553207 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6569070051852437766034 rfl
  have hBridge37 : q11EdgeS004G020082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G020082P01AtanIndex]
theorem q11EdgeS004G020082P01AtanRatio_exact : (q11EdgeS004G020082P01AtanReduced - (q11EdgeS004G020082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P01AtanReduced * ((q11EdgeS004G020082P01AtanIndex : Rat) / 4)) = q11EdgeS004G020082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P01AtanReduced = N3.frac (2228577728775000000000) (4879538376410487553207) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G020082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9759076752820975106414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2228577728775000000000 : Int) * 2 - (1 : Int) * 4879538376410487553207) * (9759076752820975106414 : Int) = (-422382918860487553207 : Int) * 4879538376410487553207 * 2 := rfl
  have hBridge16 : (q11EdgeS004G020082P01AtanReduced - ((q11EdgeS004G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-422382918860487553207) (9759076752820975106414) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2228577728775000000000 : Int) * (1 : Int) * (4879538376410487553207 : Int) = (1114288864387500000000 : Int) * 4879538376410487553207 * 2 := rfl
  have hBridge22 : (q11EdgeS004G020082P01AtanReduced * ((q11EdgeS004G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114288864387500000000) (4879538376410487553207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4879538376410487553207 + (1114288864387500000000 : Int) * 1) * (4879538376410487553207 : Int) = (5993827240797987553207 : Int) * 1 * 4879538376410487553207 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P01AtanReduced * ((q11EdgeS004G020082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5993827240797987553207) (4879538376410487553207) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9759076752820975106414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4879538376410487553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11987654481595975106414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5993827240797987553207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-422382918860487553207 : Int) * 4879538376410487553207 * (11987654481595975106414 : Int) = (-422382918860487553207 : Int) * 9759076752820975106414 * (5993827240797987553207 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P01AtanReduced - ((q11EdgeS004G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P01AtanReduced * ((q11EdgeS004G020082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-422382918860487553207) (11987654481595975106414) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P01AtanRatio = N3.frac (-422382918860487553207) (11987654481595975106414) := rfl
  have hInt35 : (11987654481595975106414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11987654481595975106414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-422382918860487553207 : Int) * 11987654481595975106414 = (-422382918860487553207 : Int) * 11987654481595975106414 := rfl
  have hBridge38 : ((q11EdgeS004G020082P01AtanReduced - ((q11EdgeS004G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P01AtanReduced * ((q11EdgeS004G020082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P01AtanDown_exact : rdn q11EdgeS004G020082P01AtanRatio = q11EdgeS004G020082P01AtanDown := by
  have hBridge1 : q11EdgeS004G020082P01AtanRatio = N3.frac (-422382918860487553207) (11987654481595975106414) := rfl
  have hInt2 : 0 < (11987654481595975106414 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-38741100803 : Int) * 11987654481595975106414 ≤ (-422382918860487553207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1971579241047446772810 rfl
  have hInt4 : (-422382918860487553207 : Int) * 1099511627776 < ((-38741100803 : Int)+1) * 11987654481595975106414 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10016075240548528333603 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P01AtanRatio) = N3.frac (-38741100803) 1099511627776 := root129_rdn_cert (-38741100803 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38741100803 : Int) * 1099511627776 = (-38741100803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P01AtanRatio) = q11EdgeS004G020082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P01AtanUp_exact : rup q11EdgeS004G020082P01AtanRatio = q11EdgeS004G020082P01AtanUp := by
  have hBridge1 : q11EdgeS004G020082P01AtanRatio = N3.frac (-422382918860487553207) (11987654481595975106414) := rfl
  have hInt2 : 0 < (11987654481595975106414 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-38741100802 : Int)-1) * 11987654481595975106414 < (-422382918860487553207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971579241047446772809 rfl
  have hInt4 : (-422382918860487553207 : Int) * 1099511627776 ≤ (-38741100802 : Int) * 11987654481595975106414 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10016075240548528333604 rfl
  have hBridge5 : (rup q11EdgeS004G020082P01AtanRatio) = N3.frac (-38741100802) 1099511627776 := root129_rup_cert (-38741100802 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P01AtanUp = N3.frac (-19370550401) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38741100802 : Int) * 549755813888 = (-19370550401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P01AtanRatio) = q11EdgeS004G020082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P01AtanH0 : Rat := ((8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G020082P01AtanH1 : Rat := ((2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G020082P01AtanH2 : Rat := ((1223340266824427882066621520665665170384674496610094410239313699241062287613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G020082P01AtanH3 : Rat := ((144549091823522514786587443347678297836018470373359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G020082P01AtanH4 : Rat := ((13284676159738067056564655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G020082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P01AtanP1 : Rat := ((1500872891428207244809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082P01AtanP2 : Rat := ((2252619436224067172110618590144914857446481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082P01AtanP3 : Rat := ((3380895446532993782772569389334774462903162807395617626182567129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082P01AtanP4 : Rat := ((5074294324454434229782079253904356102239257617872712932466025773272313909735779283361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082P01AtanP5 : Rat := ((7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082P01AtanP6 : Rat := ((11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082P01AtanH6_exact : hsum (-q11EdgeS004G020082P01AtanDown ^ 2) 6 0 = q11EdgeS004G020082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge8 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (-1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P01AtanH5_exact : hsum (-q11EdgeS004G020082P01AtanDown ^ 2) 5 1 = q11EdgeS004G020082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge8 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (-1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1500872891428207244809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH6)) = q11EdgeS004G020082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P01AtanDown ^ 2) 5 0 q11EdgeS004G020082P01AtanH6 q11EdgeS004G020082P01AtanH5 q11EdgeS004G020082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c39f2fbcb211740d : q11EdgeS004G020082P01AtanH4 = N3.frac (13284676159738067056564655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanH4_exact : hsum (-q11EdgeS004G020082P01AtanDown ^ 2) 4 2 = q11EdgeS004G020082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge8 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (-1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P01AtanH4 = N3.frac (13284676159738067056564655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c39f2fbcb211740d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1500872891428207244809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1500872891428207244809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH5) = N3.frac (-1500872891428207244809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1500872891428207244809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284676159738067056564655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH5)) = N3.frac (13284676159738067056564655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284676159738067056564655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284676159738067056564655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH5)) = q11EdgeS004G020082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P01AtanDown ^ 2) 4 1 q11EdgeS004G020082P01AtanH5 q11EdgeS004G020082P01AtanH4 q11EdgeS004G020082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2fba128a1d890bc1 : q11EdgeS004G020082P01AtanH3 = N3.frac (144549091823522514786587443347678297836018470373359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanH3_exact : hsum (-q11EdgeS004G020082P01AtanDown ^ 2) 3 3 = q11EdgeS004G020082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge8 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (-1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P01AtanH3 = N3.frac (144549091823522514786587443347678297836018470373359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2fba128a1d890bc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P01AtanH4 = N3.frac (13284676159738067056564655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c39f2fbcb211740d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1500872891428207244809 : Int) * (13284676159738067056564655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19938610319553445082479298747674444274121625895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH4) = N3.frac (-19938610319553445082479298747674444274121625895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19938610319553445082479298747674444274121625895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144549091823522514786587443347678297836018470373359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH4)) = N3.frac (144549091823522514786587443347678297836018470373359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144549091823522514786587443347678297836018470373359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144549091823522514786587443347678297836018470373359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH4)) = q11EdgeS004G020082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P01AtanDown ^ 2) 3 2 q11EdgeS004G020082P01AtanH4 q11EdgeS004G020082P01AtanH3 q11EdgeS004G020082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_117c530b2cc728a9 : q11EdgeS004G020082P01AtanH2 = N3.frac (1223340266824427882066621520665665170384674496610094410239313699241062287613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanH2_exact : hsum (-q11EdgeS004G020082P01AtanDown ^ 2) 2 4 = q11EdgeS004G020082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge8 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (-1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P01AtanH2 = N3.frac (1223340266824427882066621520665665170384674496610094410239313699241062287613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_117c530b2cc728a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P01AtanH3 = N3.frac (144549091823522514786587443347678297836018470373359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2fba128a1d890bc1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1500872891428207244809 : Int) * (144549091823522514786587443347678297836018470373359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-216949813398491666920729469835472216754368784941905547791879650944643431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH3) = N3.frac (-216949813398491666920729469835472216754368784941905547791879650944643431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-216949813398491666920729469835472216754368784941905547791879650944643431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223340266824427882066621520665665170384674496610094410239313699241062287613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH3)) = N3.frac (1223340266824427882066621520665665170384674496610094410239313699241062287613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223340266824427882066621520665665170384674496610094410239313699241062287613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223340266824427882066621520665665170384674496610094410239313699241062287613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH3)) = q11EdgeS004G020082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P01AtanDown ^ 2) 2 3 q11EdgeS004G020082P01AtanH3 q11EdgeS004G020082P01AtanH2 q11EdgeS004G020082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42186a64d6256404 : q11EdgeS004G020082P01AtanH1 = N3.frac (2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanH1_exact : hsum (-q11EdgeS004G020082P01AtanDown ^ 2) 1 5 = q11EdgeS004G020082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge8 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (-1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P01AtanH1 = N3.frac (2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42186a64d6256404
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P01AtanH2 = N3.frac (1223340266824427882066621520665665170384674496610094410239313699241062287613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_117c530b2cc728a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1500872891428207244809 : Int) * (1223340266824427882066621520665665170384674496610094410239313699241062287613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1836078243469333629899132467441760311060484332076897106150516291381785939007861755680117459250917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH2) = N3.frac (-1836078243469333629899132467441760311060484332076897106150516291381785939007861755680117459250917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1836078243469333629899132467441760311060484332076897106150516291381785939007861755680117459250917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH2)) = N3.frac (2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH2)) = q11EdgeS004G020082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P01AtanDown ^ 2) 1 4 q11EdgeS004G020082P01AtanH2 q11EdgeS004G020082P01AtanH1 q11EdgeS004G020082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4ddf92eb11593d1f : q11EdgeS004G020082P01AtanH0 = N3.frac (8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanH0_exact : hsum (-q11EdgeS004G020082P01AtanDown ^ 2) 0 6 = q11EdgeS004G020082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge8 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (-1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P01AtanH0 = N3.frac (8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ddf92eb11593d1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P01AtanH1 = N3.frac (2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42186a64d6256404
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1500872891428207244809 : Int) * (2465228948245181811536350938158390932055063238989857052182682540743281997337631973520841092952494363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3699995299585264298052638343071606740680194260150558823432266797672499970686774674248338080644994547810509311304333511667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH1) = N3.frac (-3699995299585264298052638343071606740680194260150558823432266797672499970686774674248338080644994547810509311304333511667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3699995299585264298052638343071606740680194260150558823432266797672499970686774674248338080644994547810509311304333511667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH1)) = N3.frac (8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P01AtanDown ^ 2)) * q11EdgeS004G020082P01AtanH1)) = q11EdgeS004G020082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P01AtanDown ^ 2) 0 5 q11EdgeS004G020082P01AtanH1 q11EdgeS004G020082P01AtanH0 q11EdgeS004G020082P01AtanH1_exact hBridge33
theorem q11EdgeS004G020082P01AtanP0_exact : (q11EdgeS004G020082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bd5ad8343a8c1a5b : q11EdgeS004G020082P01AtanP1 = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanP1_exact : (q11EdgeS004G020082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P01AtanP1 = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bd5ad8343a8c1a5b
  have hBridge2 : q11EdgeS004G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge10 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1500872891428207244809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P01AtanP0 * (q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1500872891428207244809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1500872891428207244809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P01AtanP0 * (q11EdgeS004G020082P01AtanDown ^ 2)) = q11EdgeS004G020082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01AtanDown ^ 2) 0 q11EdgeS004G020082P01AtanP0 q11EdgeS004G020082P01AtanP1 q11EdgeS004G020082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_933df57a43a93291 : q11EdgeS004G020082P01AtanP2 = N3.frac (2252619436224067172110618590144914857446481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanP2_exact : (q11EdgeS004G020082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P01AtanP2 = N3.frac (2252619436224067172110618590144914857446481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_933df57a43a93291
  have hBridge2 : q11EdgeS004G020082P01AtanP1 = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bd5ad8343a8c1a5b
  have hBridge3 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge10 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1500872891428207244809 : Int) * (1500872891428207244809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2252619436224067172110618590144914857446481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P01AtanP1 * (q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (2252619436224067172110618590144914857446481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2252619436224067172110618590144914857446481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2252619436224067172110618590144914857446481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P01AtanP1 * (q11EdgeS004G020082P01AtanDown ^ 2)) = q11EdgeS004G020082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01AtanDown ^ 2) 1 q11EdgeS004G020082P01AtanP1 q11EdgeS004G020082P01AtanP2 q11EdgeS004G020082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_15d1ecec82e617b9 : q11EdgeS004G020082P01AtanP3 = N3.frac (3380895446532993782772569389334774462903162807395617626182567129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanP3_exact : (q11EdgeS004G020082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P01AtanP3 = N3.frac (3380895446532993782772569389334774462903162807395617626182567129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15d1ecec82e617b9
  have hBridge2 : q11EdgeS004G020082P01AtanP2 = N3.frac (2252619436224067172110618590144914857446481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_933df57a43a93291
  have hBridge3 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge10 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2252619436224067172110618590144914857446481 : Int) * (1500872891428207244809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3380895446532993782772569389334774462903162807395617626182567129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P01AtanP2 * (q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (3380895446532993782772569389334774462903162807395617626182567129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3380895446532993782772569389334774462903162807395617626182567129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3380895446532993782772569389334774462903162807395617626182567129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P01AtanP2 * (q11EdgeS004G020082P01AtanDown ^ 2)) = q11EdgeS004G020082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01AtanDown ^ 2) 2 q11EdgeS004G020082P01AtanP2 q11EdgeS004G020082P01AtanP3 q11EdgeS004G020082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a649a7876393cdd : q11EdgeS004G020082P01AtanP4 = N3.frac (5074294324454434229782079253904356102239257617872712932466025773272313909735779283361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanP4_exact : (q11EdgeS004G020082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P01AtanP4 = N3.frac (5074294324454434229782079253904356102239257617872712932466025773272313909735779283361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a649a7876393cdd
  have hBridge2 : q11EdgeS004G020082P01AtanP3 = N3.frac (3380895446532993782772569389334774462903162807395617626182567129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15d1ecec82e617b9
  have hBridge3 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge10 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3380895446532993782772569389334774462903162807395617626182567129 : Int) * (1500872891428207244809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5074294324454434229782079253904356102239257617872712932466025773272313909735779283361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P01AtanP3 * (q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (5074294324454434229782079253904356102239257617872712932466025773272313909735779283361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5074294324454434229782079253904356102239257617872712932466025773272313909735779283361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5074294324454434229782079253904356102239257617872712932466025773272313909735779283361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P01AtanP3 * (q11EdgeS004G020082P01AtanDown ^ 2)) = q11EdgeS004G020082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01AtanDown ^ 2) 3 q11EdgeS004G020082P01AtanP3 q11EdgeS004G020082P01AtanP4 q11EdgeS004G020082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16368640dc47f3cc : q11EdgeS004G020082P01AtanP5 = N3.frac (7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanP5_exact : (q11EdgeS004G020082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P01AtanP5 = N3.frac (7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16368640dc47f3cc
  have hBridge2 : q11EdgeS004G020082P01AtanP4 = N3.frac (5074294324454434229782079253904356102239257617872712932466025773272313909735779283361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a649a7876393cdd
  have hBridge3 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge10 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5074294324454434229782079253904356102239257617872712932466025773272313909735779283361 : Int) * (1500872891428207244809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P01AtanP4 * (q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P01AtanP4 * (q11EdgeS004G020082P01AtanDown ^ 2)) = q11EdgeS004G020082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01AtanDown ^ 2) 4 q11EdgeS004G020082P01AtanP4 q11EdgeS004G020082P01AtanP5 q11EdgeS004G020082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eaded6daaa4098d7 : q11EdgeS004G020082P01AtanP6 = N3.frac (11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanP6_exact : (q11EdgeS004G020082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P01AtanP6 = N3.frac (11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eaded6daaa4098d7
  have hBridge2 : q11EdgeS004G020082P01AtanP5 = N3.frac (7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16368640dc47f3cc
  have hBridge3 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38741100803 : Int) * (-38741100803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1500872891428207244809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P01AtanDown ^ 2) = (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanDown) := pow_two q11EdgeS004G020082P01AtanDown
  have hBridge10 : (q11EdgeS004G020082P01AtanDown ^ 2) = N3.frac (1500872891428207244809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7615870794701668292246966783396438150458988837173470748830210822085188090335573350524057034747554307323049 : Int) * (1500872891428207244809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P01AtanP5 * (q11EdgeS004G020082P01AtanDown ^ 2)) = N3.frac (11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P01AtanP5 * (q11EdgeS004G020082P01AtanDown ^ 2)) = q11EdgeS004G020082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P01AtanDown ^ 2) 5 q11EdgeS004G020082P01AtanP5 q11EdgeS004G020082P01AtanP6 q11EdgeS004G020082P01AtanP5_exact hBridge19
def q11EdgeS004G020082P01AtanSeries : QI := ⟨((-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867 : Rat) / (45045 * 2 ^ 520)), ((-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G020082P01AtanShifted : QI := ⟨((6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G020082P01AtanPositive : QI := ⟨((3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401 : Rat) / (859165191650390625 * 2 ^ 520)), ((16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G020082P01AtanValue : QI := ⟨((1256047969357 : Rat) / 1099511627776), ((1256047969359 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_86284d88c8f711b3 : q11EdgeS004G020082P01AtanSeries.lo = N3.frac (-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d95b211683b715b2 : q11EdgeS004G020082P01AtanSeries.hi = N3.frac (-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanSeries_exact : atser q11EdgeS004G020082P01AtanRatio = q11EdgeS004G020082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P01AtanRatio q11EdgeS004G020082P01AtanDown q11EdgeS004G020082P01AtanUp q11EdgeS004G020082P01AtanH0 q11EdgeS004G020082P01AtanP6 q11EdgeS004G020082P01AtanSeries
    q11EdgeS004G020082P01AtanDown_exact q11EdgeS004G020082P01AtanUp_exact q11EdgeS004G020082P01AtanH0_exact q11EdgeS004G020082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P01AtanDown = N3.frac (-38741100803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082P01AtanUp = N3.frac (-19370550401) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082P01AtanH0 = N3.frac (8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ddf92eb11593d1f
  have hBridge7 : q11EdgeS004G020082P01AtanP6 = N3.frac (11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eaded6daaa4098d7
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-38741100803 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38741100802 rfl
  have hBridge11 : q11EdgeS004G020082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-38741100803 : Int) * (8943795832271552998859707292647364537811750377893108913134802403615671510317667964717472811035032591377593981574265731036173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-346492495899483515198180864279525770291652526427830275162813150645961421651752029173003461587719968386949677075774753316780863832346919 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanH0) = N3.frac (-346492495899483515198180864279525770291652526427830275162813150645961421651752029173003461587719968386949677075774753316780863832346919) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G020082P01AtanDown) = N3.frac (38741100803) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38741100803) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38741100803 : Int) * (11430454020387531422128268576716092788087605420577494720014872013227021533288434415194733911459680547533471630354562264591302641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (442828371427889971949001197726415489415603239193481933421296418323571590544578857753113541338621960962172457448106851323471613212061120723 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G020082P01AtanDown) * q11EdgeS004G020082P01AtanP6) = N3.frac (442828371427889971949001197726415489415603239193481933421296418323571590544578857753113541338621960962172457448106851323471613212061120723) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (442828371427889971949001197726415489415603239193481933421296418323571590544578857753113541338621960962172457448106851323471613212061120723 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (442828371427889971949001197726415489415603239193481933421296418323571590544578857753113541338621960962172457448106851323471613212061120723 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G020082P01AtanDown) * q11EdgeS004G020082P01AtanP6) / (13 : Rat)) = N3.frac (442828371427889971949001197726415489415603239193481933421296418323571590544578857753113541338621960962172457448106851323471613212061120723) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-346492495899483515198180864279525770291652526427830275162813150645961421651752029173003461587719968386949677075774753316780863832346919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (442828371427889971949001197726415489415603239193481933421296418323571590544578857753113541338621960962172457448106851323471613212061120723 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanH0) - (((-q11EdgeS004G020082P01AtanDown) * q11EdgeS004G020082P01AtanP6) / (13 : Rat))) = N3.frac (-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-346492495899483515198180864279525770291652526427830275162813150645961421651752029173003461587719968386949677075774753316780863832346919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (442828371427889971949001197726415489415603239193481933421296418323571590544578857753113541338621960962172457448106851323471613212061120723 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5445488419742821410564650547416101508018636332909257289572295573343652330947054889447509508247107099933463081420597122886777687816445204207460213073330427027477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanH0) + (((-q11EdgeS004G020082P01AtanDown) * q11EdgeS004G020082P01AtanP6) / (13 : Rat))) = N3.frac (-5445488419742821410564650547416101508018636332909257289572295573343652330947054889447509508247107099933463081420597122886777687816445204207460213073330427027477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-19370550401 : Int) * 1099511627776 - (-38741100803 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G020082P01AtanUp - q11EdgeS004G020082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5445488419742821410564650547416101508018636332909257289572295573343652330947054889447509508247107099933463081420597122886777687816445204207460213073330427027477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanH0) + (((-q11EdgeS004G020082P01AtanDown) * q11EdgeS004G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P01AtanUp - q11EdgeS004G020082P01AtanDown)) = N3.frac (-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G020082P01AtanSeries.lo = N3.frac (-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86284d88c8f711b3
  have hBridge53 : q11EdgeS004G020082P01AtanSeries.hi = N3.frac (-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d95b211683b715b2
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanH0) - (((-q11EdgeS004G020082P01AtanDown) * q11EdgeS004G020082P01AtanP6) / (13 : Rat))) = q11EdgeS004G020082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G020082P01AtanDown * q11EdgeS004G020082P01AtanH0) + (((-q11EdgeS004G020082P01AtanDown) * q11EdgeS004G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P01AtanUp - q11EdgeS004G020082P01AtanDown)) = q11EdgeS004G020082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b1dcc705379823ff : q11EdgeS004G020082P01AtanShifted.lo = N3.frac (6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef29f2d25a2c7a86 : q11EdgeS004G020082P01AtanShifted.hi = N3.frac (1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanShifted_exact : atanS q11EdgeS004G020082P01AtanReduced = q11EdgeS004G020082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P01AtanReduced q11EdgeS004G020082P01AtanRatio q11EdgeS004G020082P01AtanIndex q11EdgeS004G020082P01AtanSeries q11EdgeS004G020082P01AtanShifted
    q11EdgeS004G020082P01AtanIndex_exact q11EdgeS004G020082P01AtanRatio_exact q11EdgeS004G020082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P01AtanSeries.lo = N3.frac (-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86284d88c8f711b3
  have hBridge9 : q11EdgeS004G020082P01AtanSeries.hi = N3.frac (-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d95b211683b715b2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5445488419742821413633451161411379013625214633153316631222426020954482129556639068429860630721038584162539922897247312354632817931825683879118492632913993637867 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G020082P01AtanSeries.lo) = N3.frac (6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5445488419602202247115666677353517460802603156666811686235951947853201605700730019472373165888787911520968085579702718774413926488119750142986672261708586049557 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G020082P01AtanSeries.hi) = N3.frac (1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P01AtanShifted.lo = N3.frac (6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1dcc705379823ff
  have hBridge21 : q11EdgeS004G020082P01AtanShifted.hi = N3.frac (1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef29f2d25a2c7a86
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G020082P01AtanSeries.lo) = q11EdgeS004G020082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G020082P01AtanSeries.hi) = q11EdgeS004G020082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_624c289c30a2bca5 : q11EdgeS004G020082P01AtanPositive.lo = N3.frac (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_699851ce9d837b7a : q11EdgeS004G020082P01AtanPositive.hi = N3.frac (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P01AtanPositive_exact : atanP q11EdgeS004G020082P01AtanMagnitude = q11EdgeS004G020082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P01AtanMagnitude q11EdgeS004G020082P01AtanReduced q11EdgeS004G020082P01AtanShifted q11EdgeS004G020082P01AtanPositive
    q11EdgeS004G020082P01AtanReduced_exact q11EdgeS004G020082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P01AtanMagnitude = N3.frac (4879538376410487553207) (2228577728775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2228577728775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228577728774999999999 rfl
  have hInt7 : (1 : Int) * 2228577728775000000000 < (4879538376410487553207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2650960647635487553206 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P01AtanShifted.lo = N3.frac (6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1dcc705379823ff
  have hBridge24 : q11EdgeS004G020082P01AtanShifted.hi = N3.frac (1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef29f2d25a2c7a86
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1263431236643630737920053480658976815464696940972230461266728788956110808194160072530268990628357445187624468193156296569247767698203647398804288057394857518466149510355564031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P01AtanShifted.hi) = N3.frac (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6317156183204743200835275939694901509524079479371172026056160488202417776175592780919835376231737369649641373746968330171116096065383799303165183768998573319013534631380382213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P01AtanShifted.lo) = N3.frac (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P01AtanPositive.lo = N3.frac (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624c289c30a2bca5
  have hBridge46 : q11EdgeS004G020082P01AtanPositive.hi = N3.frac (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_699851ce9d837b7a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P01AtanShifted.hi) = q11EdgeS004G020082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P01AtanShifted.lo) = q11EdgeS004G020082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P01AtanValue_exact : atanI q11EdgeS004G020082P01AtanArgument = q11EdgeS004G020082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P01AtanArgument q11EdgeS004G020082P01AtanMagnitude q11EdgeS004G020082P01AtanPositive q11EdgeS004G020082P01AtanValue
    q11EdgeS004G020082P01AtanMagnitude_exact q11EdgeS004G020082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P01AtanArgument = N3.frac (4879538376410487553207) (2228577728775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2228577728775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228577728774999999999 rfl
  have hInt7 : (0 : Int) * 2228577728775000000000 ≤ (4879538376410487553207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4879538376410487553207 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P01AtanPositive.lo = N3.frac (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624c289c30a2bca5
  have hBridge10 : q11EdgeS004G020082P01AtanPositive.hi = N3.frac (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_699851ce9d837b7a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1256047969357 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2182854192967053899704550011021208836329370896813479721576340402821884895362295322586276651963435879672688104763528415679357885880114384785655353633991504314081172486331826176 rfl
  have hInt13 : (3368843359048468648074540244914102875921189621814154850310827676378412622642780257991452198911620025109710897006414322312798075393742771682616466338328131310230834436073638401 : Int) * 1099511627776 < ((1256047969357 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 766143405686580310990332586850775239902601922466717347269156790695922041818675983908061374212971175504545708966990452292845940542073765816088316871277334085918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P01AtanPositive.lo) = N3.frac (1256047969357) 1099511627776 := root129_rdn_cert (1256047969357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1256047969359 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10914271383896051260689135537574728355101556666817160244355769379045055171655365107100543397406197309849321987914938131337045000615406984020742112531454497405000089241839992831 rfl
  have hInt17 : (16844216795255753729211417628136837802672725399507554133737421158952204304730246301526715744897674264499393902905294940618543964737611267803243683870171074589514976863397350907 : Int) * 1099511627776 ≤ (1256047969359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3830716609372119792785277451785192026058307429583825099871716588543979514249491425371146733475837966036847080737656208523974131495533768987976239994889694594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G020082P01AtanPositive.hi) = N3.frac (1256047969359) 1099511627776 := root129_rup_cert (1256047969359 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P01AtanValue.lo = N3.frac (1256047969357) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082P01AtanValue.hi = N3.frac (1256047969359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1256047969357 : Int) * 1099511627776 = (1256047969357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P01AtanPositive.lo) = q11EdgeS004G020082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1256047969359 : Int) * 1099511627776 = (1256047969359 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P01AtanPositive.hi) = q11EdgeS004G020082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P01 : EV := ⟨⟨((134309217721 : Rat) / 549755813888), ((268618435447 : Rat) / 1099511627776)⟩, ⟨((1368660418345 : Rat) / 2199023255552), ((1368660418347 : Rat) / 2199023255552)⟩, ⟨((1256047969357 : Rat) / 1099511627776), ((1256047969359 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082P01AtU_exact : edge q11EdgeS004G020082P01U q11EdgeS004G020082Y = q11EdgeS004G020082P01 := by
  refine q11Edge082_exact q11EdgeS004G020082P01U q11EdgeS004G020082Y q11EdgeS004G020082P01LogArgument q11EdgeS004G020082P01AtanArgument q11EdgeS004G020082P01LogValue q11EdgeS004G020082P01AtanValue q11EdgeS004G020082P01
    q11EdgeS004G020082P01LogArgument_exact q11EdgeS004G020082P01AtanArgument_exact q11EdgeS004G020082P01LogValue_exact q11EdgeS004G020082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P01U = N3.frac (4879538376410487553207) (2878830204854364902500) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (2878830204854364902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2878830204854364902499 rfl
  have hInt18 : (0 : Int) * 2878830204854364902500 ≤ (4879538376410487553207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4879538376410487553207 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P01LogValue.lo = N3.frac (1368660418345) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G020082P01LogValue.hi = N3.frac (1368660418347) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1368660418345 : Int) * (2199023255552 : Int) = (1368660418345 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.lo) = N3.frac (1368660418345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1368660418347 : Int) * (2199023255552 : Int) = (1368660418347 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.hi) = N3.frac (1368660418347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P01AtanValue.lo = N3.frac (1256047969357) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082P01AtanValue.hi = N3.frac (1256047969359) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1368660418345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-830362837207 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.lo) - (1 : Rat)) = N3.frac (-830362837207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4879538376410487553207 : Int) * (-830362837207 : Int) * (6330614569260276581932917063680000 : Int) = (-4051787330496650765151123891772849 : Int) * 2878830204854364902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.lo) - (1 : Rat))) = N3.frac (-4051787330496650765151123891772849) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (1256047969357 : Int) * (9891585264469182159270182912 : Int) = (8747501658693980803586484375 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P01AtanValue.lo) = N3.frac (8747501658693980803586484375) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4051787330496650765151123891772849 : Int) * 9891585264469182159270182912 + (8747501658693980803586484375 : Int) * 6330614569260276581932917063680000) * (6330614569260276581932917063680000 : Int) = (1546613731067496949144226108227151 : Int) * 6330614569260276581932917063680000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P01AtanValue.lo)) = N3.frac (1546613731067496949144226108227151) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1368660418347 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-830362837205 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.hi) - (1 : Rat)) = N3.frac (-830362837205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4879538376410487553207 : Int) * (-830362837205 : Int) * (1266122913852055316386583412736000 : Int) = (-810357466097378337679660583333287 : Int) * 2878830204854364902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.hi) - (1 : Rat))) = N3.frac (-810357466097378337679660583333287) (1266122913852055316386583412736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (1256047969359 : Int) * (9891585264469182159270182912 : Int) = (8747501658707909414391328125 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P01AtanValue.hi) = N3.frac (8747501658707909414391328125) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-810357466097378337679660583333287 : Int) * 9891585264469182159270182912 + (8747501658707909414391328125 : Int) * 1266122913852055316386583412736000) * (1266122913852055316386583412736000 : Int) = (309322746217234067362429416666713 : Int) * 1266122913852055316386583412736000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P01AtanValue.hi)) = N3.frac (309322746217234067362429416666713) (1266122913852055316386583412736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6330614569260276581932917063680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (268618435442 : Int) * 6330614569260276581932917063680000 ≤ (1546613731067496949144226108227151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5710029960470232603766058622386176 rfl
  have hInt80 : (1546613731067496949144226108227151 : Int) * 1099511627776 < ((268618435442 : Int)+1) * 6330614569260276581932917063680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620584608790043978166858441293823 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P01AtanValue.lo))) = N3.frac (268618435442) 1099511627776 := root129_rdn_cert (268618435442 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1266122913852055316386583412736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((268618435447 : Int)-1) * 1266122913852055316386583412736000 < (309322746217234067362429416666713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183835710855440430604164465164287 rfl
  have hInt84 : (309322746217234067362429416666713 : Int) * 1099511627776 ≤ (268618435447 : Int) * 1266122913852055316386583412736000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1082287202996614885782418947571712 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P01AtanValue.hi))) = N3.frac (268618435447) 1099511627776 := root129_rup_cert (268618435447 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P01.g.lo = N3.frac (134309217721) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (268618435442 : Int) * 549755813888 = (134309217721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P01AtanValue.lo))) = q11EdgeS004G020082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P01.g.hi = N3.frac (268618435447) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (268618435447 : Int) * 1099511627776 = (268618435447 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P01AtanValue.hi))) = q11EdgeS004G020082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P01.l.lo = N3.frac (1368660418345) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1368660418345 : Int) * 2199023255552 = (1368660418345 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.lo) = q11EdgeS004G020082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P01.l.hi = N3.frac (1368660418347) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1368660418347 : Int) * 2199023255552 = (1368660418347 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P01LogValue.hi) = q11EdgeS004G020082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P01.a.lo = N3.frac (1256047969357) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1256047969357 : Int) * 1099511627776 = (1256047969357 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082P01AtanValue.lo = q11EdgeS004G020082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P01.a.hi = N3.frac (1256047969359) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1256047969359 : Int) * 1099511627776 = (1256047969359 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082P01AtanValue.hi = q11EdgeS004G020082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P01_exact : edge (q11EdgeS004G020082X - pinnedEdge 1) q11EdgeS004G020082Y = q11EdgeS004G020082P01 := by
  rw [q11EdgeS004G020082P01U_exact]
  exact q11EdgeS004G020082P01AtU_exact

end Li2Lean.P0.Q11Data
end
