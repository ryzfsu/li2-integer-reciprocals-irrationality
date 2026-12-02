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
def q11EdgeS003G038082P03U : Rat := ((2170596566326741683039 : Rat) / 1322437349939703711250)
def q11EdgeS003G038082P03LogArgument : Rat := ((5186325337272941396661444065583158340275521 : Rat) / 1748840544515546371384866017437023376562500)
def q11EdgeS003G038082P03AtanArgument : Rat := ((2170596566326741683039 : Rat) / 689083364712500000000)
theorem q11EdgeS003G038082P03U_exact : q11EdgeS003G038082X - pinnedEdge 3 = q11EdgeS003G038082P03U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1322437349939703711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (20 : Int) * 5289749399758814845000) * (1322437349939703711250 : Int) = (2170596566326741683039 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 3) = N3.frac (2170596566326741683039) (1322437349939703711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P03U = N3.frac (2170596566326741683039) (1322437349939703711250) := rfl
  have hInt9 : (1322437349939703711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1322437349939703711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2170596566326741683039 : Int) * 1322437349939703711250 = (2170596566326741683039 : Int) * 1322437349939703711250 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 3) = q11EdgeS003G038082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P03LogArgument_exact : q11EdgeS003G038082P03U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P03LogArgument := by
  have hBridge1 : q11EdgeS003G038082P03U = N3.frac (2170596566326741683039) (1322437349939703711250) := rfl
  have hInt2 : (1322437349939703711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1322437349939703711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1748840544515546371384866017437023376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2170596566326741683039 : Int) * (2170596566326741683039 : Int) * (1748840544515546371384866017437023376562500 : Int) = (4711489453749441106453787815583158340275521 : Int) * 1322437349939703711250 * 1322437349939703711250 := rfl
  have hBridge6 : (q11EdgeS003G038082P03U * q11EdgeS003G038082P03U) = N3.frac (4711489453749441106453787815583158340275521) (1748840544515546371384866017437023376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03U ^ 2) = (q11EdgeS003G038082P03U * q11EdgeS003G038082P03U) := pow_two q11EdgeS003G038082P03U
  have hBridge8 : (q11EdgeS003G038082P03U ^ 2) = N3.frac (4711489453749441106453787815583158340275521) (1748840544515546371384866017437023376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt10 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551266691770000000 : Int) * (551266691770000000 : Int) * (1119257948489949677686314251159694961 : Int) = (303894965455040185732900000000000000 : Int) * 1057949879951762969 * 1057949879951762969 := rfl
  have hBridge14 : (q11EdgeS003G038082Y * q11EdgeS003G038082Y) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G038082Y ^ 2) = (q11EdgeS003G038082Y * q11EdgeS003G038082Y) := pow_two q11EdgeS003G038082Y
  have hBridge16 : (q11EdgeS003G038082Y ^ 2) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := hBridge15.trans hBridge14
  have hInt17 : (1748840544515546371384866017437023376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748840544515546371384866017437023376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4711489453749441106453787815583158340275521 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 1748840544515546371384866017437023376562500) * (1748840544515546371384866017437023376562500 : Int) = (5186325337272941396661444065583158340275521 : Int) * 1748840544515546371384866017437023376562500 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P03U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (5186325337272941396661444065583158340275521) (1748840544515546371384866017437023376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P03LogArgument = N3.frac (5186325337272941396661444065583158340275521) (1748840544515546371384866017437023376562500) := rfl
  have hInt23 : (1748840544515546371384866017437023376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1748840544515546371384866017437023376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5186325337272941396661444065583158340275521 : Int) * 1748840544515546371384866017437023376562500 = (5186325337272941396661444065583158340275521 : Int) * 1748840544515546371384866017437023376562500 := rfl
  have hBridge26 : ((q11EdgeS003G038082P03U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P03AtanArgument_exact : q11EdgeS003G038082P03U / q11EdgeS003G038082Y = q11EdgeS003G038082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P03U = N3.frac (2170596566326741683039) (1322437349939703711250) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (1322437349939703711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (689083364712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2170596566326741683039 : Int) * 1057949879951762969 * (689083364712500000000 : Int) = (2170596566326741683039 : Int) * 1322437349939703711250 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P03U / q11EdgeS003G038082Y) = N3.frac (2170596566326741683039) (689083364712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P03AtanArgument = N3.frac (2170596566326741683039) (689083364712500000000) := rfl
  have hInt10 : (689083364712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (689083364712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2170596566326741683039 : Int) * 689083364712500000000 = (2170596566326741683039 : Int) * 689083364712500000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P03U / q11EdgeS003G038082Y) = q11EdgeS003G038082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P03LogK : Int := 2
def q11EdgeS003G038082P03LogDown : Rat := ((407586116959 : Rat) / 549755813888)
def q11EdgeS003G038082P03LogUp : Rat := ((815172233919 : Rat) / 1099511627776)
def q11EdgeS003G038082P03LogY : Rat := ((-142169696929 : Rat) / 957341930847)
theorem q11EdgeS003G038082P03LogK_exact : logRed q11EdgeS003G038082P03LogArgument = q11EdgeS003G038082P03LogK := by
  have hBridge1 : q11EdgeS003G038082P03LogArgument = N3.frac (5186325337272941396661444065583158340275521) (1748840544515546371384866017437023376562500) := rfl
  have hInt2 : (1748840544515546371384866017437023376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-386960260354389843769634379739285408903119 : Int) * 5186325337272941396661444065583158340275521 + (1147561342334756069018319853888911113753188 : Int) * 1748840544515546371384866017437023376562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P03LogArgument.num = (5186325337272941396661444065583158340275521 : Int) ∧ q11EdgeS003G038082P03LogArgument.den = (1748840544515546371384866017437023376562500 : Nat) := N3.canonical hInt2 (-386960260354389843769634379739285408903119) (1147561342334756069018319853888911113753188) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5186325337272941396661444065583158340275521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5186325337272941396661444065583158340275521 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5186325337272941396661444065583158340275521 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1748840544515546371384866017437023376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1748840544515546371384866017437023376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1748840544515546371384866017437023376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1748840544515546371384866017437023376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497681089031092742769732034874046753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5186325337272941396661444065583158340275521 : Int) * 1 * (3497681089031092742769732034874046753125000 : Int) = (5186325337272941396661444065583158340275521 : Int) * 1748840544515546371384866017437023376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P03LogArgument / pow2z (1 : Int)) = N3.frac (5186325337272941396661444065583158340275521) (3497681089031092742769732034874046753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3497681089031092742769732034874046753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497681089031092742769732034874046753124999 rfl
  have hInt41 : (4 : Int) * 3497681089031092742769732034874046753125000 < (5186325337272941396661444065583158340275521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568251655694453218905404057253288008326562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G038082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5186325337272941396661444065583158340275521 : Int) - (Nat.log2 1748840544515546371384866017437023376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G038082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G038082P03LogDown_exact : rdn (q11EdgeS003G038082P03LogArgument / pow2z q11EdgeS003G038082P03LogK) = q11EdgeS003G038082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogArgument = N3.frac (5186325337272941396661444065583158340275521) (1748840544515546371384866017437023376562500) := rfl
  have hInt10 : (1748840544515546371384866017437023376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5186325337272941396661444065583158340275521 : Int) * 1 * (6995362178062185485539464069748093506250000 : Int) = (5186325337272941396661444065583158340275521 : Int) * 1748840544515546371384866017437023376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P03LogArgument / pow2z q11EdgeS003G038082P03LogK) = N3.frac (5186325337272941396661444065583158340275521) (6995362178062185485539464069748093506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6995362178062185485539464069748093506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815172233918 : Int) * 6995362178062185485539464069748093506250000 ≤ (5186325337272941396661444065583158340275521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4446165274198845443064578396126800048971296 rfl
  have hInt18 : (5186325337272941396661444065583158340275521 : Int) * 1099511627776 < ((815172233918 : Int)+1) * 6995362178062185485539464069748093506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2549196903863340042474885673621293457278703 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P03LogArgument / pow2z q11EdgeS003G038082P03LogK)) = N3.frac (815172233918) 1099511627776 := root129_rdn_cert (815172233918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P03LogDown = N3.frac (407586116959) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815172233918 : Int) * 549755813888 = (407586116959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P03LogArgument / pow2z q11EdgeS003G038082P03LogK)) = q11EdgeS003G038082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P03LogUp_exact : rup (q11EdgeS003G038082P03LogArgument / pow2z q11EdgeS003G038082P03LogK) = q11EdgeS003G038082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogArgument = N3.frac (5186325337272941396661444065583158340275521) (1748840544515546371384866017437023376562500) := rfl
  have hInt10 : (1748840544515546371384866017437023376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5186325337272941396661444065583158340275521 : Int) * 1 * (6995362178062185485539464069748093506250000 : Int) = (5186325337272941396661444065583158340275521 : Int) * 1748840544515546371384866017437023376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P03LogArgument / pow2z q11EdgeS003G038082P03LogK) = N3.frac (5186325337272941396661444065583158340275521) (6995362178062185485539464069748093506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6995362178062185485539464069748093506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815172233919 : Int)-1) * 6995362178062185485539464069748093506250000 < (5186325337272941396661444065583158340275521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4446165274198845443064578396126800048971295 rfl
  have hInt18 : (5186325337272941396661444065583158340275521 : Int) * 1099511627776 ≤ (815172233919 : Int) * 6995362178062185485539464069748093506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2549196903863340042474885673621293457278704 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P03LogArgument / pow2z q11EdgeS003G038082P03LogK)) = N3.frac (815172233919) 1099511627776 := root129_rup_cert (815172233919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P03LogUp = N3.frac (815172233919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815172233919 : Int) * 1099511627776 = (815172233919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P03LogArgument / pow2z q11EdgeS003G038082P03LogK)) = q11EdgeS003G038082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P03LogY_exact : logCoordinate q11EdgeS003G038082P03LogDown = q11EdgeS003G038082P03LogY := by
  have hBridge1 : q11EdgeS003G038082P03LogDown = N3.frac (407586116959) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407586116959 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142169696929 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P03LogDown - (1 : Rat)) = N3.frac (-142169696929) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407586116959 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957341930847 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P03LogDown + (1 : Rat)) = N3.frac (957341930847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142169696929 : Int) * 549755813888 * (957341930847 : Int) = (-142169696929 : Int) * 549755813888 * (957341930847 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P03LogDown - (1 : Rat)) / (q11EdgeS003G038082P03LogDown + (1 : Rat))) = N3.frac (-142169696929) (957341930847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P03LogDown = ((q11EdgeS003G038082P03LogDown - (1 : Rat)) / (q11EdgeS003G038082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P03LogDown = N3.frac (-142169696929) (957341930847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt23 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142169696929 : Int) * 957341930847 = (-142169696929 : Int) * 957341930847 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P03LogDown = q11EdgeS003G038082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P03LogH0 : Rat := ((83605298847156411337438518007648233555624648983435492105271299021797365097077584126793227455177949047338537275738543199236 : Rat) / 82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955)
def q11EdgeS003G038082P03LogH1 : Rat := ((30588257205122542168349680724130137292124776848982194744921729374378681297522558383339044708199641 : Rat) / 90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995)
def q11EdgeS003G038082P03LogH2 : Rat := ((20076013990965689701715357227693547969909834589246382459701819472848405536 : Rat) / 98796591445922820007442037457125733875536883767352552595450190778318312555)
def q11EdgeS003G038082P03LogH3 : Rat := ((3133704848712503598119919028510189935839357497405 : Rat) / 21559455828457327658316889575544482008104678320879)
def q11EdgeS003G038082P03LogH4 : Rat := ((380127751950386549621884 : Rat) / 3360513099378827810503833)
def q11EdgeS003G038082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P03LogP1 : Rat := ((20212222724883712031041 : Rat) / 916503572557862130137409)
def q11EdgeS003G038082P03LogP2 : Rat := ((408533947480305548967339134105174609347543681 : Rat) / 839978798511324454220138554891343454861221233281)
def q11EdgeS003G038082P03LogP3 : Rat := ((8257379137147880723777964821200283391415771328825268614180975401921 : Rat) / 769843569708489506551496395769810913315871821563786124120391096973908929)
def q11EdgeS003G038082P03LogP4 : Rat := ((166899986243841052601951081455915603314077990635742581374428493262832930639978068203029761 : Rat) / 705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961)
def q11EdgeS003G038082P03LogP5 : Rat := ((3373419694740543054269494712611677869443710480544982141603630999435757086378800047168213279535884015243078811201 : Rat) / 646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049)
def q11EdgeS003G038082P03LogP6 : Rat := ((68184310214605079175599121778263405479588946661289180968280680572623859174741294805028950164681207424158243476431625311088467490490241 : Rat) / 592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041)
theorem q11EdgeS003G038082P03LogH6_exact : hsum (q11EdgeS003G038082P03LogY ^ 2) 6 0 = q11EdgeS003G038082P03LogH6 := by
  have hBridge1 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt2 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge6 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge8 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P03LogH5_exact : hsum (q11EdgeS003G038082P03LogY ^ 2) 5 1 = q11EdgeS003G038082P03LogH5 := by
  have hBridge1 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt2 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge6 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge8 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20212222724883712031041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 916503572557862130137409 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH6)) = q11EdgeS003G038082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 5 0 q11EdgeS003G038082P03LogH6 q11EdgeS003G038082P03LogH5 q11EdgeS003G038082P03LogH6_exact hBridge32
theorem q11EdgeS003G038082P03LogH4_exact : hsum (q11EdgeS003G038082P03LogY ^ 2) 4 2 = q11EdgeS003G038082P03LogH4 := by
  have hBridge1 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt2 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge6 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge8 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogH4 = N3.frac (380127751950386549621884) (3360513099378827810503833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10081539298136483431511499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20212222724883712031041 : Int) * (1 : Int) * (10081539298136483431511499 : Int) = (20212222724883712031041 : Int) * 916503572557862130137409 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH5) = N3.frac (20212222724883712031041) (10081539298136483431511499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10081539298136483431511499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3360513099378827810503833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10081539298136483431511499 + (20212222724883712031041 : Int) * 9) * (3360513099378827810503833 : Int) = (380127751950386549621884 : Int) * 9 * 10081539298136483431511499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH5)) = N3.frac (380127751950386549621884) (3360513099378827810503833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3360513099378827810503833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3360513099378827810503833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (380127751950386549621884 : Int) * 3360513099378827810503833 = (380127751950386549621884 : Int) * 3360513099378827810503833 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH5)) = q11EdgeS003G038082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 4 1 q11EdgeS003G038082P03LogH5 q11EdgeS003G038082P03LogH4 q11EdgeS003G038082P03LogH5_exact hBridge32
theorem q11EdgeS003G038082P03LogH3_exact : hsum (q11EdgeS003G038082P03LogY ^ 2) 3 3 = q11EdgeS003G038082P03LogH3 := by
  have hBridge1 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt2 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge6 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge8 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogH3 = N3.frac (3133704848712503598119919028510189935839357497405) (21559455828457327658316889575544482008104678320879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P03LogH4 = N3.frac (380127751950386549621884) (3360513099378827810503833) := rfl
  have hInt19 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3360513099378827810503833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3079922261208189665473841367934926001157811188697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20212222724883712031041 : Int) * (380127751950386549621884 : Int) * (3079922261208189665473841367934926001157811188697 : Int) = (7683226786330561806582522939323419240220901244 : Int) * 916503572557862130137409 * 3360513099378827810503833 := rfl
  have hBridge23 : ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH4) = N3.frac (7683226786330561806582522939323419240220901244) (3079922261208189665473841367934926001157811188697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3079922261208189665473841367934926001157811188697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21559455828457327658316889575544482008104678320879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3079922261208189665473841367934926001157811188697 + (7683226786330561806582522939323419240220901244 : Int) * 7) * (21559455828457327658316889575544482008104678320879 : Int) = (3133704848712503598119919028510189935839357497405 : Int) * 7 * 3079922261208189665473841367934926001157811188697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH4)) = N3.frac (3133704848712503598119919028510189935839357497405) (21559455828457327658316889575544482008104678320879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21559455828457327658316889575544482008104678320879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21559455828457327658316889575544482008104678320879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3133704848712503598119919028510189935839357497405 : Int) * 21559455828457327658316889575544482008104678320879 = (3133704848712503598119919028510189935839357497405 : Int) * 21559455828457327658316889575544482008104678320879 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH4)) = q11EdgeS003G038082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 3 2 q11EdgeS003G038082P03LogH4 q11EdgeS003G038082P03LogH3 q11EdgeS003G038082P03LogH4_exact hBridge32
theorem q11EdgeS003G038082P03LogH2_exact : hsum (q11EdgeS003G038082P03LogY ^ 2) 2 4 = q11EdgeS003G038082P03LogH2 := by
  have hBridge1 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt2 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge6 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge8 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogH2 = N3.frac (20076013990965689701715357227693547969909834589246382459701819472848405536) (98796591445922820007442037457125733875536883767352552595450190778318312555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P03LogH3 = N3.frac (3133704848712503598119919028510189935839357497405) (21559455828457327658316889575544482008104678320879) := rfl
  have hInt19 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21559455828457327658316889575544482008104678320879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19759318289184564001488407491425146775107376753470510519090038155663662511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20212222724883712031041 : Int) * (3133704848712503598119919028510189935839357497405 : Int) * (19759318289184564001488407491425146775107376753470510519090038155663662511 : Int) = (63339140356225140045389947253680238960491567155174388122356263436948605 : Int) * 916503572557862130137409 * 21559455828457327658316889575544482008104678320879 := rfl
  have hBridge23 : ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH3) = N3.frac (63339140356225140045389947253680238960491567155174388122356263436948605) (19759318289184564001488407491425146775107376753470510519090038155663662511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19759318289184564001488407491425146775107376753470510519090038155663662511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98796591445922820007442037457125733875536883767352552595450190778318312555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19759318289184564001488407491425146775107376753470510519090038155663662511 + (63339140356225140045389947253680238960491567155174388122356263436948605 : Int) * 5) * (98796591445922820007442037457125733875536883767352552595450190778318312555 : Int) = (20076013990965689701715357227693547969909834589246382459701819472848405536 : Int) * 5 * 19759318289184564001488407491425146775107376753470510519090038155663662511 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH3)) = N3.frac (20076013990965689701715357227693547969909834589246382459701819472848405536) (98796591445922820007442037457125733875536883767352552595450190778318312555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98796591445922820007442037457125733875536883767352552595450190778318312555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98796591445922820007442037457125733875536883767352552595450190778318312555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20076013990965689701715357227693547969909834589246382459701819472848405536 : Int) * 98796591445922820007442037457125733875536883767352552595450190778318312555 = (20076013990965689701715357227693547969909834589246382459701819472848405536 : Int) * 98796591445922820007442037457125733875536883767352552595450190778318312555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH3)) = q11EdgeS003G038082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 2 3 q11EdgeS003G038082P03LogH3 q11EdgeS003G038082P03LogH2 q11EdgeS003G038082P03LogH3_exact hBridge32
theorem q11EdgeS003G038082P03LogH1_exact : hsum (q11EdgeS003G038082P03LogY ^ 2) 1 5 = q11EdgeS003G038082P03LogH1 := by
  have hBridge1 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt2 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge6 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge8 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogH1 = N3.frac (30588257205122542168349680724130137292124776848982194744921729374378681297522558383339044708199641) (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P03LogH2 = N3.frac (20076013990965689701715357227693547969909834589246382459701819472848405536) (98796591445922820007442037457125733875536883767352552595450190778318312555) := rfl
  have hInt19 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98796591445922820007442037457125733875536883767352552595450190778318312555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20212222724883712031041 : Int) * (20076013990965689701715357227693547969909834589246382459701819472848405536 : Int) * (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 : Int) = (405780866213280059192507747008613428182941551284267319865283404434277215603500588473716988242976 : Int) * 916503572557862130137409 * 98796591445922820007442037457125733875536883767352552595450190778318312555 := rfl
  have hBridge23 : ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH2) = N3.frac (405780866213280059192507747008613428182941551284267319865283404434277215603500588473716988242976) (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 + (405780866213280059192507747008613428182941551284267319865283404434277215603500588473716988242976 : Int) * 3) * (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 : Int) = (30588257205122542168349680724130137292124776848982194744921729374378681297522558383339044708199641 : Int) * 3 * 90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH2)) = N3.frac (30588257205122542168349680724130137292124776848982194744921729374378681297522558383339044708199641) (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30588257205122542168349680724130137292124776848982194744921729374378681297522558383339044708199641 : Int) * 90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 = (30588257205122542168349680724130137292124776848982194744921729374378681297522558383339044708199641 : Int) * 90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH2)) = q11EdgeS003G038082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 1 4 q11EdgeS003G038082P03LogH2 q11EdgeS003G038082P03LogH1 q11EdgeS003G038082P03LogH2_exact hBridge32
theorem q11EdgeS003G038082P03LogH0_exact : hsum (q11EdgeS003G038082P03LogY ^ 2) 0 6 = q11EdgeS003G038082P03LogH0 := by
  have hBridge1 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt2 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge6 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge8 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P03LogH0 = N3.frac (83605298847156411337438518007648233555624648983435492105271299021797365097077584126793227455177949047338537275738543199236) (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P03LogH1 = N3.frac (30588257205122542168349680724130137292124776848982194744921729374378681297522558383339044708199641) (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995) := rfl
  have hInt19 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20212222724883712031041 : Int) * (30588257205122542168349680724130137292124776848982194744921729374378681297522558383339044708199641 : Int) * (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 : Int) = (618256667395965786920508994199293400608949172114848795378313313513875663888945594175227043717979781603241891934617056281 : Int) * 916503572557862130137409 * 90547429016727786327471518931364571591825505893093782275169337909833212245757173384595983159869995 := rfl
  have hBridge23 : ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH1) = N3.frac (618256667395965786920508994199293400608949172114848795378313313513875663888945594175227043717979781603241891934617056281) (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 + (618256667395965786920508994199293400608949172114848795378313313513875663888945594175227043717979781603241891934617056281 : Int) * 1) * (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 : Int) = (83605298847156411337438518007648233555624648983435492105271299021797365097077584126793227455177949047338537275738543199236 : Int) * 1 * 82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH1)) = N3.frac (83605298847156411337438518007648233555624648983435492105271299021797365097077584126793227455177949047338537275738543199236) (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83605298847156411337438518007648233555624648983435492105271299021797365097077584126793227455177949047338537275738543199236 : Int) * 82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 = (83605298847156411337438518007648233555624648983435492105271299021797365097077584126793227455177949047338537275738543199236 : Int) * 82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P03LogY ^ 2) * q11EdgeS003G038082P03LogH1)) = q11EdgeS003G038082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 0 5 q11EdgeS003G038082P03LogH1 q11EdgeS003G038082P03LogH0 q11EdgeS003G038082P03LogH1_exact hBridge32
theorem q11EdgeS003G038082P03LogP0_exact : (q11EdgeS003G038082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P03LogP0 := by
  have hBridge1 : q11EdgeS003G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P03LogP1_exact : (q11EdgeS003G038082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P03LogP1 := by
  have hBridge1 : q11EdgeS003G038082P03LogP1 = N3.frac (20212222724883712031041) (916503572557862130137409) := rfl
  have hBridge2 : q11EdgeS003G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt4 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge8 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge10 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20212222724883712031041 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 1 * 916503572557862130137409 := rfl
  have hBridge15 : (q11EdgeS003G038082P03LogP0 * (q11EdgeS003G038082P03LogY ^ 2)) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20212222724883712031041 : Int) * 916503572557862130137409 = (20212222724883712031041 : Int) * 916503572557862130137409 := rfl
  have hBridge19 : (q11EdgeS003G038082P03LogP0 * (q11EdgeS003G038082P03LogY ^ 2)) = q11EdgeS003G038082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 0 q11EdgeS003G038082P03LogP0 q11EdgeS003G038082P03LogP1 q11EdgeS003G038082P03LogP0_exact hBridge19
theorem q11EdgeS003G038082P03LogP2_exact : (q11EdgeS003G038082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P03LogP2 := by
  have hBridge1 : q11EdgeS003G038082P03LogP2 = N3.frac (408533947480305548967339134105174609347543681) (839978798511324454220138554891343454861221233281) := rfl
  have hBridge2 : q11EdgeS003G038082P03LogP1 = N3.frac (20212222724883712031041) (916503572557862130137409) := rfl
  have hBridge3 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt4 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge8 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge10 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge9.trans hBridge8
  have hInt11 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (839978798511324454220138554891343454861221233281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20212222724883712031041 : Int) * (20212222724883712031041 : Int) * (839978798511324454220138554891343454861221233281 : Int) = (408533947480305548967339134105174609347543681 : Int) * 916503572557862130137409 * 916503572557862130137409 := rfl
  have hBridge15 : (q11EdgeS003G038082P03LogP1 * (q11EdgeS003G038082P03LogY ^ 2)) = N3.frac (408533947480305548967339134105174609347543681) (839978798511324454220138554891343454861221233281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (839978798511324454220138554891343454861221233281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (839978798511324454220138554891343454861221233281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408533947480305548967339134105174609347543681 : Int) * 839978798511324454220138554891343454861221233281 = (408533947480305548967339134105174609347543681 : Int) * 839978798511324454220138554891343454861221233281 := rfl
  have hBridge19 : (q11EdgeS003G038082P03LogP1 * (q11EdgeS003G038082P03LogY ^ 2)) = q11EdgeS003G038082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 1 q11EdgeS003G038082P03LogP1 q11EdgeS003G038082P03LogP2 q11EdgeS003G038082P03LogP1_exact hBridge19
theorem q11EdgeS003G038082P03LogP3_exact : (q11EdgeS003G038082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P03LogP3 := by
  have hBridge1 : q11EdgeS003G038082P03LogP3 = N3.frac (8257379137147880723777964821200283391415771328825268614180975401921) (769843569708489506551496395769810913315871821563786124120391096973908929) := rfl
  have hBridge2 : q11EdgeS003G038082P03LogP2 = N3.frac (408533947480305548967339134105174609347543681) (839978798511324454220138554891343454861221233281) := rfl
  have hBridge3 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt4 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge8 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge10 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge9.trans hBridge8
  have hInt11 : (839978798511324454220138554891343454861221233281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769843569708489506551496395769810913315871821563786124120391096973908929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (408533947480305548967339134105174609347543681 : Int) * (20212222724883712031041 : Int) * (769843569708489506551496395769810913315871821563786124120391096973908929 : Int) = (8257379137147880723777964821200283391415771328825268614180975401921 : Int) * 839978798511324454220138554891343454861221233281 * 916503572557862130137409 := rfl
  have hBridge15 : (q11EdgeS003G038082P03LogP2 * (q11EdgeS003G038082P03LogY ^ 2)) = N3.frac (8257379137147880723777964821200283391415771328825268614180975401921) (769843569708489506551496395769810913315871821563786124120391096973908929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769843569708489506551496395769810913315871821563786124120391096973908929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769843569708489506551496395769810913315871821563786124120391096973908929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8257379137147880723777964821200283391415771328825268614180975401921 : Int) * 769843569708489506551496395769810913315871821563786124120391096973908929 = (8257379137147880723777964821200283391415771328825268614180975401921 : Int) * 769843569708489506551496395769810913315871821563786124120391096973908929 := rfl
  have hBridge19 : (q11EdgeS003G038082P03LogP2 * (q11EdgeS003G038082P03LogY ^ 2)) = q11EdgeS003G038082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 2 q11EdgeS003G038082P03LogP2 q11EdgeS003G038082P03LogP3 q11EdgeS003G038082P03LogP2_exact hBridge19
theorem q11EdgeS003G038082P03LogP4_exact : (q11EdgeS003G038082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P03LogP4 := by
  have hBridge1 : q11EdgeS003G038082P03LogP4 = N3.frac (166899986243841052601951081455915603314077990635742581374428493262832930639978068203029761) (705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961) := rfl
  have hBridge2 : q11EdgeS003G038082P03LogP3 = N3.frac (8257379137147880723777964821200283391415771328825268614180975401921) (769843569708489506551496395769810913315871821563786124120391096973908929) := rfl
  have hBridge3 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt4 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge8 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge10 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge9.trans hBridge8
  have hInt11 : (769843569708489506551496395769810913315871821563786124120391096973908929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8257379137147880723777964821200283391415771328825268614180975401921 : Int) * (20212222724883712031041 : Int) * (705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961 : Int) = (166899986243841052601951081455915603314077990635742581374428493262832930639978068203029761 : Int) * 769843569708489506551496395769810913315871821563786124120391096973908929 * 916503572557862130137409 := rfl
  have hBridge15 : (q11EdgeS003G038082P03LogP3 * (q11EdgeS003G038082P03LogY ^ 2)) = N3.frac (166899986243841052601951081455915603314077990635742581374428493262832930639978068203029761) (705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166899986243841052601951081455915603314077990635742581374428493262832930639978068203029761 : Int) * 705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961 = (166899986243841052601951081455915603314077990635742581374428493262832930639978068203029761 : Int) * 705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961 := rfl
  have hBridge19 : (q11EdgeS003G038082P03LogP3 * (q11EdgeS003G038082P03LogY ^ 2)) = q11EdgeS003G038082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 3 q11EdgeS003G038082P03LogP3 q11EdgeS003G038082P03LogP4 q11EdgeS003G038082P03LogP3_exact hBridge19
theorem q11EdgeS003G038082P03LogP5_exact : (q11EdgeS003G038082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P03LogP5 := by
  have hBridge1 : q11EdgeS003G038082P03LogP5 = N3.frac (3373419694740543054269494712611677869443710480544982141603630999435757086378800047168213279535884015243078811201) (646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049) := rfl
  have hBridge2 : q11EdgeS003G038082P03LogP4 = N3.frac (166899986243841052601951081455915603314077990635742581374428493262832930639978068203029761) (705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961) := rfl
  have hBridge3 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt4 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge8 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge10 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge9.trans hBridge8
  have hInt11 : (705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166899986243841052601951081455915603314077990635742581374428493262832930639978068203029761 : Int) * (20212222724883712031041 : Int) * (646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049 : Int) = (3373419694740543054269494712611677869443710480544982141603630999435757086378800047168213279535884015243078811201 : Int) * 705564381948528205149128718945697960455783162803328173572748087609089965551354597802046622024961 * 916503572557862130137409 := rfl
  have hBridge15 : (q11EdgeS003G038082P03LogP4 * (q11EdgeS003G038082P03LogY ^ 2)) = N3.frac (3373419694740543054269494712611677869443710480544982141603630999435757086378800047168213279535884015243078811201) (646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3373419694740543054269494712611677869443710480544982141603630999435757086378800047168213279535884015243078811201 : Int) * 646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049 = (3373419694740543054269494712611677869443710480544982141603630999435757086378800047168213279535884015243078811201 : Int) * 646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049 := rfl
  have hBridge19 : (q11EdgeS003G038082P03LogP4 * (q11EdgeS003G038082P03LogY ^ 2)) = q11EdgeS003G038082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 4 q11EdgeS003G038082P03LogP4 q11EdgeS003G038082P03LogP5 q11EdgeS003G038082P03LogP4_exact hBridge19
theorem q11EdgeS003G038082P03LogP6_exact : (q11EdgeS003G038082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P03LogP6 := by
  have hBridge1 : q11EdgeS003G038082P03LogP6 = N3.frac (68184310214605079175599121778263405479588946661289180968280680572623859174741294805028950164681207424158243476431625311088467490490241) (592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041) := rfl
  have hBridge2 : q11EdgeS003G038082P03LogP5 = N3.frac (3373419694740543054269494712611677869443710480544982141603630999435757086378800047168213279535884015243078811201) (646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049) := rfl
  have hBridge3 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hInt4 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge8 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge10 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge9.trans hBridge8
  have hInt11 : (646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3373419694740543054269494712611677869443710480544982141603630999435757086378800047168213279535884015243078811201 : Int) * (20212222724883712031041 : Int) * (592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041 : Int) = (68184310214605079175599121778263405479588946661289180968280680572623859174741294805028950164681207424158243476431625311088467490490241 : Int) * 646652276725406069224815654650251481727395063464836181635529758765845372206664715838581821387999760512223080912757866049 * 916503572557862130137409 := rfl
  have hBridge15 : (q11EdgeS003G038082P03LogP5 * (q11EdgeS003G038082P03LogY ^ 2)) = N3.frac (68184310214605079175599121778263405479588946661289180968280680572623859174741294805028950164681207424158243476431625311088467490490241) (592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68184310214605079175599121778263405479588946661289180968280680572623859174741294805028950164681207424158243476431625311088467490490241 : Int) * 592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041 = (68184310214605079175599121778263405479588946661289180968280680572623859174741294805028950164681207424158243476431625311088467490490241 : Int) * 592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041 := rfl
  have hBridge19 : (q11EdgeS003G038082P03LogP5 * (q11EdgeS003G038082P03LogY ^ 2)) = q11EdgeS003G038082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03LogY ^ 2) 5 q11EdgeS003G038082P03LogP5 q11EdgeS003G038082P03LogP6 q11EdgeS003G038082P03LogP5_exact hBridge19
def q11EdgeS003G038082P03LogPositive : QI := ⟨((1195248740197 : Rat) / 1099511627776), ((1195248740277 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P03LogPositive_exact : logPos q11EdgeS003G038082P03LogArgument q11EdgeS003G038082P03LogK = q11EdgeS003G038082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P03LogArgument q11EdgeS003G038082P03LogK q11EdgeS003G038082P03LogDown q11EdgeS003G038082P03LogUp q11EdgeS003G038082P03LogY q11EdgeS003G038082P03LogH0 q11EdgeS003G038082P03LogP6 q11EdgeS003G038082P03LogPositive
    q11EdgeS003G038082P03LogDown_exact q11EdgeS003G038082P03LogUp_exact q11EdgeS003G038082P03LogY_exact q11EdgeS003G038082P03LogH0_exact q11EdgeS003G038082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P03LogDown = N3.frac (407586116959) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G038082P03LogUp = N3.frac (815172233919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082P03LogY = N3.frac (-142169696929) (957341930847) := rfl
  have hBridge7 : q11EdgeS003G038082P03LogH0 = N3.frac (83605298847156411337438518007648233555624648983435492105271299021797365097077584126793227455177949047338537275738543199236) (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955) := rfl
  have hBridge8 : q11EdgeS003G038082P03LogP6 = N3.frac (68184310214605079175599121778263405479588946661289180968280680572623859174741294805028950164681207424158243476431625311088467490490241) (592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407586116959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407586116958 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957341930847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957341930846 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142169696929 : Int) * 1 < (0 : Int) * 957341930847 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142169696928 rfl
  have hBridge16 : q11EdgeS003G038082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082P03LogY) = N3.frac (142169696929) (957341930847) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142169696929) (957341930847))
  have hInt18 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142169696929 : Int) * (83605298847156411337438518007648233555624648983435492105271299021797365097077584126793227455177949047338537275738543199236 : Int) * (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 : Int) = (-11886139998758700093302893656318258268645364409257031853828392745251065560702282798905694255952410947823924118553917991279356184346244 : Int) * 957341930847 * 82987042179760445550518009013448940155015699811320643309892985708283489433188638532618000411459969265735295383803926142955 := rfl
  have hBridge22 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0) = N3.frac (-11886139998758700093302893656318258268645364409257031853828392745251065560702282798905694255952410947823924118553917991279356184346244) (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11886139998758700093302893656318258268645364409257031853828392745251065560702282798905694255952410947823924118553917991279356184346244 : Int) * (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 : Int) = (-23772279997517400186605787312636516537290728818514063707656785490502131121404565597811388511904821895647848237107835982558712368692488 : Int) * 1 * 79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) = N3.frac (-23772279997517400186605787312636516537290728818514063707656785490502131121404565597811388511904821895647848237107835982558712368692488) (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (567377428018691719712268136796853061255895134297142529014962955249531011327216855945622714763483206572230083666365972133545333774417285206122317848209333727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142169696929 : Int) * (68184310214605079175599121778263405479588946661289180968280680572623859174741294805028950164681207424158243476431625311088467490490241 : Int) * (567377428018691719712268136796853061255895134297142529014962955249531011327216855945622714763483206572230083666365972133545333774417285206122317848209333727 : Int) = (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889 : Int) * 957341930847 * 592659121821509942147263116113718326228096696842626152172462146685098785012934913484534040039469361442049795651329922650383535681490969985927041 := rfl
  have hBridge32 : ((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) = N3.frac (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889) (567377428018691719712268136796853061255895134297142529014962955249531011327216855945622714763483206572230083666365972133545333774417285206122317848209333727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957341930847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142169696929 : Int) * (-142169696929 : Int) * (916503572557862130137409 : Int) = (20212222724883712031041 : Int) * 957341930847 * 957341930847 := rfl
  have hBridge37 : (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) = N3.frac (20212222724883712031041) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082P03LogY ^ 2) = (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogY) := pow_two q11EdgeS003G038082P03LogY
  have hBridge39 : (q11EdgeS003G038082P03LogY ^ 2) = N3.frac (20212222724883712031041) (916503572557862130137409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 916503572557862130137409 - (20212222724883712031041 : Int) * 1) * (916503572557862130137409 : Int) = (896291349832978418106368 : Int) * 1 * 916503572557862130137409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2)) = N3.frac (896291349832978418106368) (916503572557862130137409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (567377428018691719712268136796853061255895134297142529014962955249531011327216855945622714763483206572230083666365972133545333774417285206122317848209333727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (916503572557862130137409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (554864701077344788630288004287729692781524050600648452100925586562515168497813578551814215100323935501120050517836674848772457084024733490495924805623087104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (896291349832978418106368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889 : Int) * 916503572557862130137409 * (554864701077344788630288004287729692781524050600648452100925586562515168497813578551814215100323935501120050517836674848772457084024733490495924805623087104 : Int) = (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889 : Int) * 567377428018691719712268136796853061255895134297142529014962955249531011327216855945622714763483206572230083666365972133545333774417285206122317848209333727 * (896291349832978418106368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))) = N3.frac (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889) (554864701077344788630288004287729692781524050600648452100925586562515168497813578551814215100323935501120050517836674848772457084024733490495924805623087104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (554864701077344788630288004287729692781524050600648452100925586562515168497813578551814215100323935501120050517836674848772457084024733490495924805623087104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889 : Int) * (277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552 : Int) = (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889 : Int) * 1 * 554864701077344788630288004287729692781524050600648452100925586562515168497813578551814215100323935501120050517836674848772457084024733490495924805623087104 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2)))) = N3.frac (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889) (277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G038082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G038082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G038082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815172233919 : Int) * 549755813888 - (407586116959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G038082P03LogUp - q11EdgeS003G038082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815172233918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407586116959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (815172233918 : Int) = (1 : Int) * 1099511627776 * (407586116959 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082P03LogUp - q11EdgeS003G038082P03LogDown) / q11EdgeS003G038082P03LogDown) = N3.frac (1) (815172233918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23772279997517400186605787312636516537290728818514063707656785490502131121404565597811388511904821895647848237107835982558712368692488 : Int) * 277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552 - (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889 : Int) * 79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885) * (15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360 : Int) = (-4565761913586523731948665051356713514960164413705825048119582618081072462302247938670568139891658484090422084715429631751412985455964063814714778526776464663 : Int) * 79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 * 277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) = N3.frac (-4565761913586523731948665051356713514960164413705825048119582618081072462302247938670568139891658484090422084715429631751412985455964063814714778526776464663) (15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1455190589869211357816020976821190505170050753738196604993386614844242776268946972863663760686770269992904795574236732324718720418041245554794114318336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4565761913586523731948665051356713514960164413705825048119582618081072462302247938670568139891658484090422084715429631751412985455964063814714778526776464663 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360) * (1455190589869211357816020976821190505170050753738196604993386614844242776268946972863663760686770269992904795574236732324718720418041245554794114318336000000000000000000000 : Int) = (1581897521909083142770492820830045879204474862826403032975626689717013984624917707259500130911529963399696354325263217569235094368566080001874606496064682584493479685405849 : Int) * 15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) + ((q11EdgeS003G038082P03LogK : Rat) * L2.lo)) = N3.frac (1581897521909083142770492820830045879204474862826403032975626689717013984624917707259500130911529963399696354325263217569235094368566080001874606496064682584493479685405849) (1455190589869211357816020976821190505170050753738196604993386614844242776268946972863663760686770269992904795574236732324718720418041245554794114318336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23772279997517400186605787312636516537290728818514063707656785490502131121404565597811388511904821895647848237107835982558712368692488 : Int) * 277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552 + (9693742718523323055818976315214271896964598442333829274687099119215792233187345934412007989983771899394362227981275524868332766230066752602169889 : Int) * 79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885) * (15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360 : Int) = (-4565761912520212032911099515216626120286594505039719219462861397865491559188510793019960087106337605192207175782049786673472677720447459529407435740537776873 : Int) * 79446975195653296607249920629981357958848481548968638255323123914909891656019532816799661303775327443106304519928736585355921046232885 * 277432350538672394315144002143864846390762025300324226050462793281257584248906789275907107550161967750560025258918337424386228542012366745247962402811543552 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) = N3.frac (-4565761912520212032911099515216626120286594505039719219462861397865491559188510793019960087106337605192207175782049786673472677720447459529407435740537776873) (15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815172233918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2179825611375283098190417159701795221641701627359690347539350518638452447669981915739270130751272603754400198462929794048748938544382881569805418879233556480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4565761912520212032911099515216626120286594505039719219462861397865491559188510793019960087106337605192207175782049786673472677720447459529407435740537776873 : Int) * 815172233918 + (1 : Int) * 15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360) * (2179825611375283098190417159701795221641701627359690347539350518638452447669981915739270130751272603754400198462929794048748938544382881569805418879233556480 : Int) = (-652251701785927651445894249554445224375797655629821059103762268798067638067566768532716527643877297292794918315053320027459929733702173421123615626021806479 : Int) * 15258779279626981687332920117912566551491911391517832432775453630469167133689873410174890915258908226280801389240508558341242569810680170988637932154634895360 * 815172233918 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) + ((q11EdgeS003G038082P03LogUp - q11EdgeS003G038082P03LogDown) / q11EdgeS003G038082P03LogDown)) = N3.frac (-652251701785927651445894249554445224375797655629821059103762268798067638067566768532716527643877297292794918315053320027459929733702173421123615626021806479) (2179825611375283098190417159701795221641701627359690347539350518638452447669981915739270130751272603754400198462929794048748938544382881569805418879233556480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2179825611375283098190417159701795221641701627359690347539350518638452447669981915739270130751272603754400198462929794048748938544382881569805418879233556480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (207884369981315908259431568117312929310007250534028086427626659263463253752706710409094822955252895713272113653462390332102674345434463650684873474048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-652251701785927651445894249554445224375797655629821059103762268798067638067566768532716527643877297292794918315053320027459929733702173421123615626021806479 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2179825611375283098190417159701795221641701627359690347539350518638452447669981915739270130751272603754400198462929794048748938544382881569805418879233556480) * (207884369981315908259431568117312929310007250534028086427626659263463253752706710409094822955252895713272113653462390332102674345434463650684873474048000000000000000000000 : Int) = (225985360287508526216166982160046615410278333965893972050131905109469702858453594810974487214208079459043332272532956862729449452327528354426637759841106765054370681358753 : Int) * 2179825611375283098190417159701795221641701627359690347539350518638452447669981915739270130751272603754400198462929794048748938544382881569805418879233556480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) + ((q11EdgeS003G038082P03LogUp - q11EdgeS003G038082P03LogDown) / q11EdgeS003G038082P03LogDown)) + ((q11EdgeS003G038082P03LogK : Rat) * L2.hi)) = N3.frac (225985360287508526216166982160046615410278333965893972050131905109469702858453594810974487214208079459043332272532956862729449452327528354426637759841106765054370681358753) (207884369981315908259431568117312929310007250534028086427626659263463253752706710409094822955252895713272113653462390332102674345434463650684873474048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1455190589869211357816020976821190505170050753738196604993386614844242776268946972863663760686770269992904795574236732324718720418041245554794114318336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1195248740197 : Int) * 1455190589869211357816020976821190505170050753738196604993386614844242776268946972863663760686770269992904795574236732324718720418041245554794114318336000000000000000000000 ≤ (1581897521909083142770492820830045879204474862826403032975626689717013984624917707259500130911529963399696354325263217569235094368566080001874606496064682584493479685405849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1372442959783505963712375054632045709402930421006915635320889323222507751847985579955943970424832409636743008246962886361401570128198247226039469308992505358973425181261824 rfl
  have hInt115 : (1581897521909083142770492820830045879204474862826403032975626689717013984624917707259500130911529963399696354325263217569235094368566080001874606496064682584493479685405849 : Int) * 1099511627776 < ((1195248740197 : Int)+1) * 1455190589869211357816020976821190505170050753738196604993386614844242776268946972863663760686770269992904795574236732324718720418041245554794114318336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82747630085705394103645922189144795767120332731280969672497291621735024420961392907719790261937860356161787327273845963317150289842998328754645009343494641026574818738175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) + ((q11EdgeS003G038082P03LogK : Rat) * L2.lo))) = N3.frac (1195248740197) 1099511627776 := root129_rdn_cert (1195248740197 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (207884369981315908259431568117312929310007250534028086427626659263463253752706710409094822955252895713272113653462390332102674345434463650684873474048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1195248740277 : Int)-1) * 207884369981315908259431568117312929310007250534028086427626659263463253752706710409094822955252895713272113653462390332102674345434463650684873474048000000000000000000000 < (225985360287508526216166982160046615410278333965893972050131905109469702858453594810974487214208079459043332272532956862729449452327528354426637759841106765054370681358753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26578015532163014172842917920972978842032301243161333336264421114526911010781715001553922493789452391122604556524359949746862473620013993281684005088701004052730455523327 rfl
  have hInt119 : (225985360287508526216166982160046615410278333965893972050131905109469702858453594810974487214208079459043332272532956862729449452327528354426637759841106765054370681358753 : Int) * 1099511627776 ≤ (1195248740277 : Int) * 207884369981315908259431568117312929310007250534028086427626659263463253752706710409094822955252895713272113653462390332102674345434463650684873474048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181306354449152894086588650196339950467974949290866753091362238148936342741924995407540900461463443322149509096938030382355811871814449657403189468959298995947269544476672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) + ((q11EdgeS003G038082P03LogUp - q11EdgeS003G038082P03LogDown) / q11EdgeS003G038082P03LogDown)) + ((q11EdgeS003G038082P03LogK : Rat) * L2.hi))) = N3.frac (1195248740277) 1099511627776 := root129_rup_cert (1195248740277 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082P03LogPositive.lo = N3.frac (1195248740197) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G038082P03LogPositive.hi = N3.frac (1195248740277) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1195248740197 : Int) * 1099511627776 = (1195248740197 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) + ((q11EdgeS003G038082P03LogK : Rat) * L2.lo))) = q11EdgeS003G038082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1195248740277 : Int) * 1099511627776 = (1195248740277 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082P03LogY * q11EdgeS003G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P03LogY) * q11EdgeS003G038082P03LogP6) / ((1 : Rat) - (q11EdgeS003G038082P03LogY ^ 2))))) + ((q11EdgeS003G038082P03LogUp - q11EdgeS003G038082P03LogDown) / q11EdgeS003G038082P03LogDown)) + ((q11EdgeS003G038082P03LogK : Rat) * L2.hi))) = q11EdgeS003G038082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082P03LogValue : QI := ⟨((1195248740197 : Rat) / 1099511627776), ((1195248740277 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P03LogValue_exact : logI q11EdgeS003G038082P03LogArgument = q11EdgeS003G038082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P03LogArgument q11EdgeS003G038082P03LogK q11EdgeS003G038082P03LogPositive q11EdgeS003G038082P03LogValue q11EdgeS003G038082P03LogK_exact q11EdgeS003G038082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P03LogArgument = N3.frac (5186325337272941396661444065583158340275521) (1748840544515546371384866017437023376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1748840544515546371384866017437023376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1748840544515546371384866017437023376562499 rfl
  have hInt7 : (0 : Int) * 1748840544515546371384866017437023376562500 < (5186325337272941396661444065583158340275521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5186325337272941396661444065583158340275520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P03LogPositive.lo = N3.frac (1195248740197) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082P03LogPositive.hi = N3.frac (1195248740277) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082P03LogValue.lo = N3.frac (1195248740197) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082P03LogValue.hi = N3.frac (1195248740277) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1195248740197 : Int) * 1099511627776 = (1195248740197 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082P03LogPositive.lo = q11EdgeS003G038082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1195248740277 : Int) * 1099511627776 = (1195248740277 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082P03LogPositive.hi = q11EdgeS003G038082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P03AtanMagnitude : Rat := ((2170596566326741683039 : Rat) / 689083364712500000000)
def q11EdgeS003G038082P03AtanReduced : Rat := ((689083364712500000000 : Rat) / 2170596566326741683039)
def q11EdgeS003G038082P03AtanRatio : Rat := ((585736892523258316961 : Rat) / 9371469630019466732156)
def q11EdgeS003G038082P03AtanDown : Rat := ((68721828013 : Rat) / 1099511627776)
def q11EdgeS003G038082P03AtanUp : Rat := ((34360914007 : Rat) / 549755813888)
def q11EdgeS003G038082P03AtanIndex : Nat := 1
theorem q11EdgeS003G038082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P03AtanArgument = q11EdgeS003G038082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P03AtanArgument = N3.frac (2170596566326741683039) (689083364712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (689083364712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689083364712499999999 rfl
  have hInt5 : (0 : Int) * 689083364712500000000 ≤ (2170596566326741683039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2170596566326741683039 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P03AtanMagnitude = N3.frac (2170596566326741683039) (689083364712500000000) := rfl
  have hInt8 : (689083364712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (689083364712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2170596566326741683039 : Int) * 689083364712500000000 = (2170596566326741683039 : Int) * 689083364712500000000 := rfl
  have hBridge11 : q11EdgeS003G038082P03AtanArgument = q11EdgeS003G038082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P03AtanMagnitude = q11EdgeS003G038082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P03AtanMagnitude = N3.frac (2170596566326741683039) (689083364712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (689083364712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689083364712499999999 rfl
  have hInt5 : (1 : Int) * 689083364712500000000 < (2170596566326741683039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1481513201614241683038 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (689083364712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 689083364712500000000 * (2170596566326741683039 : Int) = (689083364712500000000 : Int) * 1 * (2170596566326741683039 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P03AtanMagnitude) = N3.frac (689083364712500000000) (2170596566326741683039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P03AtanReduced = N3.frac (689083364712500000000) (2170596566326741683039) := rfl
  have hInt14 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (689083364712500000000 : Int) * 2170596566326741683039 = (689083364712500000000 : Int) * 2170596566326741683039 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P03AtanMagnitude) = q11EdgeS003G038082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P03AtanIndex_exact : atIdx q11EdgeS003G038082P03AtanReduced = q11EdgeS003G038082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P03AtanReduced = N3.frac (689083364712500000000) (2170596566326741683039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2170596566326741683039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170596566326741683038 rfl
  have hInt12 : (1 : Int) * 2170596566326741683039 ≤ (689083364712500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3342070351373258316961 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2170596566326741683039 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170596566326741683038 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (689083364712500000000 : Int) * 8 < (3 : Int) * 2170596566326741683039 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999122781280225049116 rfl
  have hBridge25 : q11EdgeS003G038082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082P03AtanIndex]
theorem q11EdgeS003G038082P03AtanRatio_exact : (q11EdgeS003G038082P03AtanReduced - (q11EdgeS003G038082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P03AtanReduced * ((q11EdgeS003G038082P03AtanIndex : Rat) / 4)) = q11EdgeS003G038082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P03AtanReduced = N3.frac (689083364712500000000) (2170596566326741683039) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8682386265306966732156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((689083364712500000000 : Int) * 4 - (1 : Int) * 2170596566326741683039) * (8682386265306966732156 : Int) = (585736892523258316961 : Int) * 2170596566326741683039 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082P03AtanReduced - ((q11EdgeS003G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (585736892523258316961) (8682386265306966732156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (689083364712500000000 : Int) * (1 : Int) * (2170596566326741683039 : Int) = (172270841178125000000 : Int) * 2170596566326741683039 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082P03AtanReduced * ((q11EdgeS003G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (172270841178125000000) (2170596566326741683039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2170596566326741683039 + (172270841178125000000 : Int) * 1) * (2170596566326741683039 : Int) = (2342867407504866683039 : Int) * 1 * 2170596566326741683039 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P03AtanReduced * ((q11EdgeS003G038082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2342867407504866683039) (2170596566326741683039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8682386265306966732156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2170596566326741683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9371469630019466732156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2342867407504866683039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (585736892523258316961 : Int) * 2170596566326741683039 * (9371469630019466732156 : Int) = (585736892523258316961 : Int) * 8682386265306966732156 * (2342867407504866683039 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P03AtanReduced - ((q11EdgeS003G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P03AtanReduced * ((q11EdgeS003G038082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (585736892523258316961) (9371469630019466732156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P03AtanRatio = N3.frac (585736892523258316961) (9371469630019466732156) := rfl
  have hInt35 : (9371469630019466732156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9371469630019466732156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (585736892523258316961 : Int) * 9371469630019466732156 = (585736892523258316961 : Int) * 9371469630019466732156 := rfl
  have hBridge38 : ((q11EdgeS003G038082P03AtanReduced - ((q11EdgeS003G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P03AtanReduced * ((q11EdgeS003G038082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P03AtanDown_exact : rdn q11EdgeS003G038082P03AtanRatio = q11EdgeS003G038082P03AtanDown := by
  have hBridge1 : q11EdgeS003G038082P03AtanRatio = N3.frac (585736892523258316961) (9371469630019466732156) := rfl
  have hInt2 : 0 < (9371469630019466732156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68721828013 : Int) * 9371469630019466732156 ≤ (585736892523258316961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3453181411919490822708 rfl
  have hInt4 : (585736892523258316961 : Int) * 1099511627776 < ((68721828013 : Int)+1) * 9371469630019466732156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5918288218099975909447 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P03AtanRatio) = N3.frac (68721828013) 1099511627776 := root129_rdn_cert (68721828013 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68721828013 : Int) * 1099511627776 = (68721828013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P03AtanRatio) = q11EdgeS003G038082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P03AtanUp_exact : rup q11EdgeS003G038082P03AtanRatio = q11EdgeS003G038082P03AtanUp := by
  have hBridge1 : q11EdgeS003G038082P03AtanRatio = N3.frac (585736892523258316961) (9371469630019466732156) := rfl
  have hInt2 : 0 < (9371469630019466732156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68721828014 : Int)-1) * 9371469630019466732156 < (585736892523258316961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3453181411919490822707 rfl
  have hInt4 : (585736892523258316961 : Int) * 1099511627776 ≤ (68721828014 : Int) * 9371469630019466732156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5918288218099975909448 rfl
  have hBridge5 : (rup q11EdgeS003G038082P03AtanRatio) = N3.frac (68721828014) 1099511627776 := root129_rup_cert (68721828014 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P03AtanUp = N3.frac (34360914007) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68721828014 : Int) * 549755813888 = (34360914007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P03AtanRatio) = q11EdgeS003G038082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P03AtanH0 : Rat := ((8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G038082P03AtanH1 : Rat := ((2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G038082P03AtanH2 : Rat := ((1221018765479883751809229114110539174643640570065050529168143829908414826013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G038082P03AtanH3 : Rat := ((144250444863319577927861777112922789731606657861679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G038082P03AtanH4 : Rat := ((13255679808951885758014415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P03AtanP1 : Rat := ((4722689645448351528169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082P03AtanP2 : Rat := ((22303797487225076264008343312821477600492561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082P03AtanP3 : Rat := ((105333913447094829143736754355292698015115166227496287991466450809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082P03AtanP4 : Rat := ((497459382351147625992195931579701807430344096553414351411862875028315079656509816338721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082P03AtanP5 : Rat := ((2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082P03AtanP6 : Rat := ((11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082P03AtanH6_exact : hsum (-q11EdgeS003G038082P03AtanDown ^ 2) 6 0 = q11EdgeS003G038082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge8 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (-4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P03AtanH5_exact : hsum (-q11EdgeS003G038082P03AtanDown ^ 2) 5 1 = q11EdgeS003G038082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge8 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (-4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4722689645448351528169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH6)) = q11EdgeS003G038082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P03AtanDown ^ 2) 5 0 q11EdgeS003G038082P03AtanH6 q11EdgeS003G038082P03AtanH5 q11EdgeS003G038082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fea6b8fb906d3f2e : q11EdgeS003G038082P03AtanH4 = N3.frac (13255679808951885758014415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanH4_exact : hsum (-q11EdgeS003G038082P03AtanDown ^ 2) 4 2 = q11EdgeS003G038082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge8 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (-4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P03AtanH4 = N3.frac (13255679808951885758014415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fea6b8fb906d3f2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4722689645448351528169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4722689645448351528169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH5) = N3.frac (-4722689645448351528169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4722689645448351528169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13255679808951885758014415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH5)) = N3.frac (13255679808951885758014415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13255679808951885758014415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13255679808951885758014415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH5)) = q11EdgeS003G038082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P03AtanDown ^ 2) 4 1 q11EdgeS003G038082P03AtanH5 q11EdgeS003G038082P03AtanH4 q11EdgeS003G038082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c96cbc05732e5cd : q11EdgeS003G038082P03AtanH3 = N3.frac (144250444863319577927861777112922789731606657861679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanH3_exact : hsum (-q11EdgeS003G038082P03AtanDown ^ 2) 3 3 = q11EdgeS003G038082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge8 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (-4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P03AtanH3 = N3.frac (144250444863319577927861777112922789731606657861679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c96cbc05732e5cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P03AtanH4 = N3.frac (13255679808951885758014415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fea6b8fb906d3f2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4722689645448351528169 : Int) * (13255679808951885758014415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-62602461777115853471860189427032744904380556135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH4) = N3.frac (-62602461777115853471860189427032744904380556135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-62602461777115853471860189427032744904380556135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144250444863319577927861777112922789731606657861679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH4)) = N3.frac (144250444863319577927861777112922789731606657861679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144250444863319577927861777112922789731606657861679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144250444863319577927861777112922789731606657861679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH4)) = q11EdgeS003G038082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P03AtanDown ^ 2) 3 2 q11EdgeS003G038082P03AtanH4 q11EdgeS003G038082P03AtanH3 q11EdgeS003G038082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cf0e4d7c5fab5285 : q11EdgeS003G038082P03AtanH2 = N3.frac (1221018765479883751809229114110539174643640570065050529168143829908414826013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanH2_exact : hsum (-q11EdgeS003G038082P03AtanDown ^ 2) 2 4 = q11EdgeS003G038082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge8 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (-4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P03AtanH2 = N3.frac (1221018765479883751809229114110539174643640570065050529168143829908414826013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf0e4d7c5fab5285
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P03AtanH3 = N3.frac (144250444863319577927861777112922789731606657861679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c96cbc05732e5cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4722689645448351528169 : Int) * (144250444863319577927861777112922789731606657861679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-681250082307317718399210780860671364961154093950681762025853517474135751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH3) = N3.frac (-681250082307317718399210780860671364961154093950681762025853517474135751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-681250082307317718399210780860671364961154093950681762025853517474135751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221018765479883751809229114110539174643640570065050529168143829908414826013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH3)) = N3.frac (1221018765479883751809229114110539174643640570065050529168143829908414826013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221018765479883751809229114110539174643640570065050529168143829908414826013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221018765479883751809229114110539174643640570065050529168143829908414826013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH3)) = q11EdgeS003G038082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P03AtanDown ^ 2) 2 3 q11EdgeS003G038082P03AtanH3 q11EdgeS003G038082P03AtanH2 q11EdgeS003G038082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6cd1da043ffa7251 : q11EdgeS003G038082P03AtanH1 = N3.frac (2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanH1_exact : hsum (-q11EdgeS003G038082P03AtanDown ^ 2) 1 5 = q11EdgeS003G038082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge8 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (-4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P03AtanH1 = N3.frac (2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cd1da043ffa7251
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P03AtanH2 = N3.frac (1221018765479883751809229114110539174643640570065050529168143829908414826013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf0e4d7c5fab5285
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4722689645448351528169 : Int) * (1221018765479883751809229114110539174643640570065050529168143829908414826013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5766492680629976079899128057394507737325674205488127336090395049869851391668697929940304803460197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH2) = N3.frac (-5766492680629976079899128057394507737325674205488127336090395049869851391668697929940304803460197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5766492680629976079899128057394507737325674205488127336090395049869851391668697929940304803460197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH2)) = N3.frac (2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH2)) = q11EdgeS003G038082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P03AtanDown ^ 2) 1 4 q11EdgeS003G038082P03AtanH2 q11EdgeS003G038082P03AtanH1 q11EdgeS003G038082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_57c29d3fa510464b : q11EdgeS003G038082P03AtanH0 = N3.frac (8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanH0_exact : hsum (-q11EdgeS003G038082P03AtanDown ^ 2) 0 6 = q11EdgeS003G038082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge8 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (-4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P03AtanH0 = N3.frac (8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57c29d3fa510464b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P03AtanH1 = N3.frac (2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6cd1da043ffa7251
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4722689645448351528169 : Int) * (2461298533808021169086350942568438184628798049116445821952742661984793931884971137346580905608285083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11623949099972350952097849109333720104989415529304373853866775853607728909773671903471755323224767924508736094470457003027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH1) = N3.frac (-11623949099972350952097849109333720104989415529304373853866775853607728909773671903471755323224767924508736094470457003027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11623949099972350952097849109333720104989415529304373853866775853607728909773671903471755323224767924508736094470457003027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH1)) = N3.frac (8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P03AtanDown ^ 2)) * q11EdgeS003G038082P03AtanH1)) = q11EdgeS003G038082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P03AtanDown ^ 2) 0 5 q11EdgeS003G038082P03AtanH1 q11EdgeS003G038082P03AtanH0 q11EdgeS003G038082P03AtanH1_exact hBridge33
theorem q11EdgeS003G038082P03AtanP0_exact : (q11EdgeS003G038082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a51fbb11426f63a : q11EdgeS003G038082P03AtanP1 = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanP1_exact : (q11EdgeS003G038082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P03AtanP1 = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a51fbb11426f63a
  have hBridge2 : q11EdgeS003G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge10 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4722689645448351528169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P03AtanP0 * (q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4722689645448351528169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4722689645448351528169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P03AtanP0 * (q11EdgeS003G038082P03AtanDown ^ 2)) = q11EdgeS003G038082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03AtanDown ^ 2) 0 q11EdgeS003G038082P03AtanP0 q11EdgeS003G038082P03AtanP1 q11EdgeS003G038082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1cf51fc23c7ad2c4 : q11EdgeS003G038082P03AtanP2 = N3.frac (22303797487225076264008343312821477600492561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanP2_exact : (q11EdgeS003G038082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P03AtanP2 = N3.frac (22303797487225076264008343312821477600492561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cf51fc23c7ad2c4
  have hBridge2 : q11EdgeS003G038082P03AtanP1 = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a51fbb11426f63a
  have hBridge3 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge10 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4722689645448351528169 : Int) * (4722689645448351528169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22303797487225076264008343312821477600492561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P03AtanP1 * (q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (22303797487225076264008343312821477600492561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22303797487225076264008343312821477600492561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22303797487225076264008343312821477600492561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P03AtanP1 * (q11EdgeS003G038082P03AtanDown ^ 2)) = q11EdgeS003G038082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03AtanDown ^ 2) 1 q11EdgeS003G038082P03AtanP1 q11EdgeS003G038082P03AtanP2 q11EdgeS003G038082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc2d513218261794 : q11EdgeS003G038082P03AtanP3 = N3.frac (105333913447094829143736754355292698015115166227496287991466450809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanP3_exact : (q11EdgeS003G038082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P03AtanP3 = N3.frac (105333913447094829143736754355292698015115166227496287991466450809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc2d513218261794
  have hBridge2 : q11EdgeS003G038082P03AtanP2 = N3.frac (22303797487225076264008343312821477600492561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cf51fc23c7ad2c4
  have hBridge3 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge10 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22303797487225076264008343312821477600492561 : Int) * (4722689645448351528169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (105333913447094829143736754355292698015115166227496287991466450809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P03AtanP2 * (q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (105333913447094829143736754355292698015115166227496287991466450809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105333913447094829143736754355292698015115166227496287991466450809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (105333913447094829143736754355292698015115166227496287991466450809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P03AtanP2 * (q11EdgeS003G038082P03AtanDown ^ 2)) = q11EdgeS003G038082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03AtanDown ^ 2) 2 q11EdgeS003G038082P03AtanP2 q11EdgeS003G038082P03AtanP3 q11EdgeS003G038082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_56d887e883a83b49 : q11EdgeS003G038082P03AtanP4 = N3.frac (497459382351147625992195931579701807430344096553414351411862875028315079656509816338721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanP4_exact : (q11EdgeS003G038082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P03AtanP4 = N3.frac (497459382351147625992195931579701807430344096553414351411862875028315079656509816338721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56d887e883a83b49
  have hBridge2 : q11EdgeS003G038082P03AtanP3 = N3.frac (105333913447094829143736754355292698015115166227496287991466450809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc2d513218261794
  have hBridge3 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge10 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105333913447094829143736754355292698015115166227496287991466450809 : Int) * (4722689645448351528169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (497459382351147625992195931579701807430344096553414351411862875028315079656509816338721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P03AtanP3 * (q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (497459382351147625992195931579701807430344096553414351411862875028315079656509816338721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (497459382351147625992195931579701807430344096553414351411862875028315079656509816338721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (497459382351147625992195931579701807430344096553414351411862875028315079656509816338721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P03AtanP3 * (q11EdgeS003G038082P03AtanDown ^ 2)) = q11EdgeS003G038082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03AtanDown ^ 2) 3 q11EdgeS003G038082P03AtanP3 q11EdgeS003G038082P03AtanP4 q11EdgeS003G038082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_57d6fb14d4ffe2b7 : q11EdgeS003G038082P03AtanP5 = N3.frac (2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanP5_exact : (q11EdgeS003G038082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P03AtanP5 = N3.frac (2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57d6fb14d4ffe2b7
  have hBridge2 : q11EdgeS003G038082P03AtanP4 = N3.frac (497459382351147625992195931579701807430344096553414351411862875028315079656509816338721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_56d887e883a83b49
  have hBridge3 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge10 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (497459382351147625992195931579701807430344096553414351411862875028315079656509816338721 : Int) * (4722689645448351528169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P03AtanP4 * (q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P03AtanP4 * (q11EdgeS003G038082P03AtanDown ^ 2)) = q11EdgeS003G038082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03AtanDown ^ 2) 4 q11EdgeS003G038082P03AtanP4 q11EdgeS003G038082P03AtanP5 q11EdgeS003G038082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ed31e749d428391 : q11EdgeS003G038082P03AtanP6 = N3.frac (11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanP6_exact : (q11EdgeS003G038082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P03AtanP6 = N3.frac (11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ed31e749d428391
  have hBridge2 : q11EdgeS003G038082P03AtanP5 = N3.frac (2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57d6fb14d4ffe2b7
  have hBridge3 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68721828013 : Int) * (68721828013 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4722689645448351528169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P03AtanDown ^ 2) = (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanDown) := pow_two q11EdgeS003G038082P03AtanDown
  have hBridge10 : (q11EdgeS003G038082P03AtanDown ^ 2) = N3.frac (4722689645448351528169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2349346274060897321418820483167103728930893995162416281518426940446317411225172001572952619008460084876931849 : Int) * (4722689645448351528169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P03AtanP5 * (q11EdgeS003G038082P03AtanDown ^ 2)) = N3.frac (11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P03AtanP5 * (q11EdgeS003G038082P03AtanDown ^ 2)) = q11EdgeS003G038082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P03AtanDown ^ 2) 5 q11EdgeS003G038082P03AtanP5 q11EdgeS003G038082P03AtanP6 q11EdgeS003G038082P03AtanP5_exact hBridge19
def q11EdgeS003G038082P03AtanSeries : QI := ⟨((9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227 : Rat) / (45045 * 2 ^ 520)), ((9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G038082P03AtanShifted : QI := ⟨((4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G038082P03AtanPositive : QI := ⟨((18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G038082P03AtanValue : QI := ⟨((694559694001 : Rat) / 549755813888), ((347279847001 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_deb685537666ca76 : q11EdgeS003G038082P03AtanSeries.lo = N3.frac (9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48945fc1c69d6769 : q11EdgeS003G038082P03AtanSeries.hi = N3.frac (9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanSeries_exact : atser q11EdgeS003G038082P03AtanRatio = q11EdgeS003G038082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P03AtanRatio q11EdgeS003G038082P03AtanDown q11EdgeS003G038082P03AtanUp q11EdgeS003G038082P03AtanH0 q11EdgeS003G038082P03AtanP6 q11EdgeS003G038082P03AtanSeries
    q11EdgeS003G038082P03AtanDown_exact q11EdgeS003G038082P03AtanUp_exact q11EdgeS003G038082P03AtanH0_exact q11EdgeS003G038082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P03AtanDown = N3.frac (68721828013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P03AtanUp = N3.frac (34360914007) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P03AtanH0 = N3.frac (8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57c29d3fa510464b
  have hBridge7 : q11EdgeS003G038082P03AtanP6 = N3.frac (11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ed31e749d428391
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68721828013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68721828013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68721828013 : Int) * (8935871878471165912205662081881102424447441156623955098104367894559736281378581067488249393792452818000895754791099607544813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (614089450378498701198185767075828644327714377723449237967762912774013115083535022661905420738656452376074748540695767972846436176246569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanH0) = N3.frac (614089450378498701198185767075828644327714377723449237967762912774013115083535022661905420738656452376074748540695767972846436176246569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68721828013 : Int) * (11095233322080064871446249803392704524168269889402128125232894821508168146858412141403744907331990388713981059237015445795216754481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (762484716124092853511412133562588504208818845211259580418445123493802664663088725443819193915793666186171222601425740469363409819499329076253 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanP6) = N3.frac (762484716124092853511412133562588504208818845211259580418445123493802664663088725443819193915793666186171222601425740469363409819499329076253) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (762484716124092853511412133562588504208818845211259580418445123493802664663088725443819193915793666186171222601425740469363409819499329076253 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (762484716124092853511412133562588504208818845211259580418445123493802664663088725443819193915793666186171222601425740469363409819499329076253 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanP6) / (13 : Rat)) = N3.frac (762484716124092853511412133562588504208818845211259580418445123493802664663088725443819193915793666186171222601425740469363409819499329076253) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((614089450378498701198185767075828644327714377723449237967762912774013115083535022661905420738656452376074748540695767972846436176246569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (762484716124092853511412133562588504208818845211259580418445123493802664663088725443819193915793666186171222601425740469363409819499329076253 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanH0) - ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanP6) / (13 : Rat))) = N3.frac (9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((614089450378498701198185767075828644327714377723449237967762912774013115083535022661905420738656452376074748540695767972846436176246569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (762484716124092853511412133562588504208818845211259580418445123493802664663088725443819193915793666186171222601425740469363409819499329076253 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9651051697501810669448206882317504896099225139335220161576769672577158529914935444594491726841543835576671414887031301348964422381960423227618544059189589648517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanH0) + ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanP6) / (13 : Rat))) = N3.frac (9651051697501810669448206882317504896099225139335220161576769672577158529914935444594491726841543835576671414887031301348964422381960423227618544059189589648517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34360914007 : Int) * 1099511627776 - (68721828013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G038082P03AtanUp - q11EdgeS003G038082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9651051697501810669448206882317504896099225139335220161576769672577158529914935444594491726841543835576671414887031301348964422381960423227618544059189589648517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanH0) + ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P03AtanUp - q11EdgeS003G038082P03AtanDown)) = N3.frac (9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082P03AtanSeries.lo = N3.frac (9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_deb685537666ca76
  have hBridge52 : q11EdgeS003G038082P03AtanSeries.hi = N3.frac (9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48945fc1c69d6769
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanH0) - ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanP6) / (13 : Rat))) = q11EdgeS003G038082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanH0) + ((q11EdgeS003G038082P03AtanDown * q11EdgeS003G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P03AtanUp - q11EdgeS003G038082P03AtanDown)) = q11EdgeS003G038082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_399b73382e49779f : q11EdgeS003G038082P03AtanShifted.lo = N3.frac (4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00abfcbe2406fab2 : q11EdgeS003G038082P03AtanShifted.hi = N3.frac (4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanShifted_exact : atanS q11EdgeS003G038082P03AtanReduced = q11EdgeS003G038082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P03AtanReduced q11EdgeS003G038082P03AtanRatio q11EdgeS003G038082P03AtanIndex q11EdgeS003G038082P03AtanSeries q11EdgeS003G038082P03AtanShifted
    q11EdgeS003G038082P03AtanIndex_exact q11EdgeS003G038082P03AtanRatio_exact q11EdgeS003G038082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P03AtanSeries.lo = N3.frac (9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_deb685537666ca76
  have hBridge9 : q11EdgeS003G038082P03AtanSeries.hi = N3.frac (9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48945fc1c69d6769
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9651051697501805385429124142354030062013139550596885994462172358548266230090229632542025611636676509909657578436924631182391794501578970539188494928839091215227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082P03AtanSeries.lo) = N3.frac (4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9651051697642429832897190752380088943315258315577665764913113298067609255161260314569628069199863023989166410727925705461328183710285877292092084870811430626437 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082P03AtanSeries.hi) = N3.frac (4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P03AtanShifted.lo = N3.frac (4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_399b73382e49779f
  have hBridge21 : q11EdgeS003G038082P03AtanShifted.hi = N3.frac (4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00abfcbe2406fab2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082P03AtanSeries.lo) = q11EdgeS003G038082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082P03AtanSeries.hi) = q11EdgeS003G038082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_df030634c48463ae : q11EdgeS003G038082P03AtanPositive.lo = N3.frac (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d933c1b4a9f97fb : q11EdgeS003G038082P03AtanPositive.hi = N3.frac (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P03AtanPositive_exact : atanP q11EdgeS003G038082P03AtanMagnitude = q11EdgeS003G038082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P03AtanMagnitude q11EdgeS003G038082P03AtanReduced q11EdgeS003G038082P03AtanShifted q11EdgeS003G038082P03AtanPositive
    q11EdgeS003G038082P03AtanReduced_exact q11EdgeS003G038082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P03AtanMagnitude = N3.frac (2170596566326741683039) (689083364712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (689083364712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689083364712499999999 rfl
  have hInt7 : (1 : Int) * 689083364712500000000 < (2170596566326741683039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1481513201614241683038 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P03AtanShifted.lo = N3.frac (4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_399b73382e49779f
  have hBridge24 : q11EdgeS003G038082P03AtanShifted.hi = N3.frac (4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00abfcbe2406fab2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4532603459447552258770561306369417492428274344379212968571501767522921657085348628006637806050864690640903022643070196421579735368676098335505059997153916769662298088885660533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P03AtanShifted.hi) = N3.frac (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4532603459434141266360159826588586899708864546093213562908694049950299527908521741968180388538034535177935194721718163311162493170176784789974192430909831874361681147016565899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P03AtanShifted.lo) = N3.frac (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P03AtanPositive.lo = N3.frac (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df030634c48463ae
  have hBridge46 : q11EdgeS003G038082P03AtanPositive.hi = N3.frac (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d933c1b4a9f97fb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P03AtanShifted.hi) = q11EdgeS003G038082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P03AtanShifted.lo) = q11EdgeS003G038082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P03AtanValue_exact : atanI q11EdgeS003G038082P03AtanArgument = q11EdgeS003G038082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P03AtanArgument q11EdgeS003G038082P03AtanMagnitude q11EdgeS003G038082P03AtanPositive q11EdgeS003G038082P03AtanValue
    q11EdgeS003G038082P03AtanMagnitude_exact q11EdgeS003G038082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P03AtanArgument = N3.frac (2170596566326741683039) (689083364712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (689083364712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 689083364712499999999 rfl
  have hInt7 : (0 : Int) * 689083364712500000000 ≤ (2170596566326741683039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2170596566326741683039 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P03AtanPositive.lo = N3.frac (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df030634c48463ae
  have hBridge10 : q11EdgeS003G038082P03AtanPositive.hi = N3.frac (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d933c1b4a9f97fb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1389119388002 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8335506580555797681974248136342236177603561064002589724262476140342528489892930916374523810877130553921701665278455692849878851008310997620273969049820790472957197164899991552 rfl
  have hInt13 : (18628769519012944671202407321495980964501158469552713589316280559149695497099353024601968141649022660845773803354782897988649480091055997071598711981461027373822621643260351627 : Int) * 1099511627776 < ((1389119388002 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6409481412712373371500164853017684203556303032398395619965009827246506196011925616097166320004904721964467403374138647011140281102629755388444383476523401527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P03AtanPositive.lo) = N3.frac (1389119388002) 1099511627776 := root129_rdn_cert (1389119388002 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1389119388004 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8336060763601168246079344294679760371372739411998072788367960811734780118013727178034835725110465725980274492715046632992456348092586870213969202083547891613317128443444330495 rfl
  have hInt17 : (18628769519026355663686533741243152412487940332785512596884887597204322552997317340478370732591377098971100081930545107478497567632818282316434675208259816034166830347761167221 : Int) * 1099511627776 ≤ (1389119388004 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6408927229667002807395068694680160009787124684402912555859525155854254567891129354436854405771569549905894575937547706868562784018353882794749150442796300386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G038082P03AtanPositive.hi) = N3.frac (1389119388004) 1099511627776 := root129_rup_cert (1389119388004 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P03AtanValue.lo = N3.frac (694559694001) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G038082P03AtanValue.hi = N3.frac (347279847001) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1389119388002 : Int) * 549755813888 = (694559694001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P03AtanPositive.lo) = q11EdgeS003G038082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1389119388004 : Int) * 274877906944 = (347279847001 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P03AtanPositive.hi) = q11EdgeS003G038082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P03 : EV := ⟨⟨((-99948550555 : Rat) / 1099511627776), ((-12493568811 : Rat) / 137438953472)⟩, ⟨((1195248740197 : Rat) / 2199023255552), ((1195248740277 : Rat) / 2199023255552)⟩, ⟨((694559694001 : Rat) / 549755813888), ((347279847001 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G038082P03AtU_exact : edge q11EdgeS003G038082P03U q11EdgeS003G038082Y = q11EdgeS003G038082P03 := by
  refine q11Edge082_exact q11EdgeS003G038082P03U q11EdgeS003G038082Y q11EdgeS003G038082P03LogArgument q11EdgeS003G038082P03AtanArgument q11EdgeS003G038082P03LogValue q11EdgeS003G038082P03AtanValue q11EdgeS003G038082P03
    q11EdgeS003G038082P03LogArgument_exact q11EdgeS003G038082P03AtanArgument_exact q11EdgeS003G038082P03LogValue_exact q11EdgeS003G038082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P03U = N3.frac (2170596566326741683039) (1322437349939703711250) := rfl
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
  have hInt17 : 0 < (1322437349939703711250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1322437349939703711249 rfl
  have hInt18 : (0 : Int) * 1322437349939703711250 ≤ (2170596566326741683039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2170596566326741683039 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P03LogValue.lo = N3.frac (1195248740197) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082P03LogValue.hi = N3.frac (1195248740277) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1195248740197 : Int) * (2199023255552 : Int) = (1195248740197 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.lo) = N3.frac (1195248740197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1195248740277 : Int) * (2199023255552 : Int) = (1195248740277 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.hi) = N3.frac (1195248740277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P03AtanValue.lo = N3.frac (694559694001) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G038082P03AtanValue.hi = N3.frac (347279847001) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1195248740197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1003774515355 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1003774515355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1322437349939703711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (581614097305593345203054313472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2170596566326741683039 : Int) * (-1003774515355 : Int) * (581614097305593345203054313472000 : Int) = (-435757903279170449093749849712769 : Int) * 1322437349939703711250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.lo) - (1 : Rat))) = N3.frac (-435757903279170449093749849712769) (581614097305593345203054313472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (694559694001 : Int) * (4543860135199948009398861824 : Int) = (2991309568349334258373203125 : Int) * 1057949879951762969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P03AtanValue.lo) = N3.frac (2991309568349334258373203125) (4543860135199948009398861824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (581614097305593345203054313472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (581614097305593345203054313472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-435757903279170449093749849712769 : Int) * 4543860135199948009398861824 + (2991309568349334258373203125 : Int) * 581614097305593345203054313472000) * (581614097305593345203054313472000 : Int) = (-52870278530455664021979849712769 : Int) * 581614097305593345203054313472000 * 4543860135199948009398861824 := rfl
  have hBridge57 : ((q11EdgeS003G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P03AtanValue.lo)) = N3.frac (-52870278530455664021979849712769) (581614097305593345203054313472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1195248740277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1003774515275 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1003774515275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1322437349939703711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (116322819461118669040610862694400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2170596566326741683039 : Int) * (-1003774515275 : Int) * (116322819461118669040610862694400 : Int) = (-87151580648888180806504396556829 : Int) * 1322437349939703711250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.hi) - (1 : Rat))) = N3.frac (-87151580648888180806504396556829) (116322819461118669040610862694400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (347279847001 : Int) * (2271930067599974004699430912 : Int) = (1495654784176820514701328125 : Int) * 1057949879951762969 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P03AtanValue.hi) = N3.frac (1495654784176820514701328125) (2271930067599974004699430912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (116322819461118669040610862694400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (116322819461118669040610862694400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-87151580648888180806504396556829 : Int) * 2271930067599974004699430912 + (1495654784176820514701328125 : Int) * 116322819461118669040610862694400) * (116322819461118669040610862694400 : Int) = (-10574055699034970453796396556829 : Int) * 116322819461118669040610862694400 * 2271930067599974004699430912 := rfl
  have hBridge77 : ((q11EdgeS003G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P03AtanValue.hi)) = N3.frac (-10574055699034970453796396556829) (116322819461118669040610862694400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (581614097305593345203054313472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-99948550555 : Int) * 581614097305593345203054313472000 ≤ (-52870278530455664021979849712769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56973407493017190508520334688256 rfl
  have hInt80 : (-52870278530455664021979849712769 : Int) * 1099511627776 < ((-99948550555 : Int)+1) * 581614097305593345203054313472000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524640689812576154694533978783743 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P03AtanValue.lo))) = N3.frac (-99948550555) 1099511627776 := root129_rdn_cert (-99948550555 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (116322819461118669040610862694400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-99948550488 : Int)-1) * 116322819461118669040610862694400 < (-10574055699034970453796396556829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92421149024234624330829498679295 rfl
  have hInt84 : (-10574055699034970453796396556829 : Int) * 1099511627776 ≤ (-99948550488 : Int) * 116322819461118669040610862694400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23901670436884044709781364015104 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P03AtanValue.hi))) = N3.frac (-99948550488) 1099511627776 := root129_rup_cert (-99948550488 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P03.g.lo = N3.frac (-99948550555) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-99948550555 : Int) * 1099511627776 = (-99948550555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P03AtanValue.lo))) = q11EdgeS003G038082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P03.g.hi = N3.frac (-12493568811) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-99948550488 : Int) * 137438953472 = (-12493568811 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P03AtanValue.hi))) = q11EdgeS003G038082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P03.l.lo = N3.frac (1195248740197) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1195248740197 : Int) * 2199023255552 = (1195248740197 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.lo) = q11EdgeS003G038082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P03.l.hi = N3.frac (1195248740277) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1195248740277 : Int) * 2199023255552 = (1195248740277 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P03LogValue.hi) = q11EdgeS003G038082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P03.a.lo = N3.frac (694559694001) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (694559694001 : Int) * 549755813888 = (694559694001 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G038082P03AtanValue.lo = q11EdgeS003G038082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P03.a.hi = N3.frac (347279847001) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (347279847001 : Int) * 274877906944 = (347279847001 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G038082P03AtanValue.hi = q11EdgeS003G038082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P03_exact : edge (q11EdgeS003G038082X - pinnedEdge 3) q11EdgeS003G038082Y = q11EdgeS003G038082P03 := by
  rw [q11EdgeS003G038082P03U_exact]
  exact q11EdgeS003G038082P03AtU_exact

end Li2Lean.P0.Q11Data
end
