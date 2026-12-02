/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082P02U : Rat := ((2380945289732409328829 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082P02LogArgument : Rat := ((5689615456769756044452167298117746250511241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082P02AtanArgument : Rat := ((2380945289732409328829 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082P02U_exact : q11EdgeS001G025082X - pinnedEdge 2 = q11EdgeS001G025082P02U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (16 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (2380945289732409328829 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 2) = N3.frac (2380945289732409328829) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P02U = N3.frac (2380945289732409328829) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2380945289732409328829 : Int) * 1253160120374639605000 = (2380945289732409328829 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 2) = q11EdgeS001G025082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P02LogArgument_exact : q11EdgeS001G025082P02U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P02LogArgument := by
  have hBridge1 : q11EdgeS001G025082P02U = N3.frac (2380945289732409328829) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2380945289732409328829 : Int) * (2380945289732409328829 : Int) * (1570410287297381224857460033634556025000000 : Int) = (5668900472698946603726542298117746250511241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082P02U * q11EdgeS001G025082P02U) = N3.frac (5668900472698946603726542298117746250511241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02U ^ 2) = (q11EdgeS001G025082P02U * q11EdgeS001G025082P02U) := pow_two q11EdgeS001G025082P02U
  have hBridge8 : (q11EdgeS001G025082P02U ^ 2) = N3.frac (5668900472698946603726542298117746250511241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5668900472698946603726542298117746250511241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (5689615456769756044452167298117746250511241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P02U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (5689615456769756044452167298117746250511241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P02LogArgument = N3.frac (5689615456769756044452167298117746250511241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5689615456769756044452167298117746250511241 : Int) * 1570410287297381224857460033634556025000000 = (5689615456769756044452167298117746250511241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082P02U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P02AtanArgument_exact : q11EdgeS001G025082P02U / q11EdgeS001G025082Y = q11EdgeS001G025082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P02U = N3.frac (2380945289732409328829) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2380945289732409328829 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (2380945289732409328829 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P02U / q11EdgeS001G025082Y) = N3.frac (2380945289732409328829) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P02AtanArgument = N3.frac (2380945289732409328829) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2380945289732409328829 : Int) * 143927009525000000000 = (2380945289732409328829 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P02U / q11EdgeS001G025082Y) = q11EdgeS001G025082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P02LogK : Int := 2
def q11EdgeS001G025082P02LogDown : Rat := ((995885980067 : Rat) / 1099511627776)
def q11EdgeS001G025082P02LogUp : Rat := ((248971495017 : Rat) / 274877906944)
def q11EdgeS001G025082P02LogY : Rat := ((-103625647709 : Rat) / 2095397607843)
theorem q11EdgeS001G025082P02LogK_exact : logRed q11EdgeS001G025082P02LogArgument = q11EdgeS001G025082P02LogK := by
  have hBridge1 : q11EdgeS001G025082P02LogArgument = N3.frac (5689615456769756044452167298117746250511241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-622179686978302840324680364769335571437639 : Int) * 5689615456769756044452167298117746250511241 + (2254164527928601211080363913308917976371084 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P02LogArgument.num = (5689615456769756044452167298117746250511241 : Int) ∧ q11EdgeS001G025082P02LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (-622179686978302840324680364769335571437639) (2254164527928601211080363913308917976371084) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5689615456769756044452167298117746250511241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5689615456769756044452167298117746250511241 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5689615456769756044452167298117746250511241 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5689615456769756044452167298117746250511241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (5689615456769756044452167298117746250511241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P02LogArgument / pow2z (2 : Int)) = N3.frac (5689615456769756044452167298117746250511241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6281641149189524899429840134538224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6281641149189524899429840134538224099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5689615456769756044452167298117746250511241 : Int) * 3 ≤ (4 : Int) * 6281641149189524899429840134538224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8057718226448831464362858643799657648466277 rfl
  have hBridge42 : (q11EdgeS001G025082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6281641149189524899429840134538224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6281641149189524899429840134538224099999999 rfl
  have hInt45 : (2 : Int) * 6281641149189524899429840134538224100000000 ≤ (5689615456769756044452167298117746250511241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4505564071930218334496821625276790551533723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G025082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5689615456769756044452167298117746250511241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G025082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G025082P02LogDown_exact : rdn (q11EdgeS001G025082P02LogArgument / pow2z q11EdgeS001G025082P02LogK) = q11EdgeS001G025082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogArgument = N3.frac (5689615456769756044452167298117746250511241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5689615456769756044452167298117746250511241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (5689615456769756044452167298117746250511241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P02LogArgument / pow2z q11EdgeS001G025082P02LogK) = N3.frac (5689615456769756044452167298117746250511241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6281641149189524899429840134538224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995885980067 : Int) * 6281641149189524899429840134538224100000000 ≤ (5689615456769756044452167298117746250511241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2598060083231528234788596509956249395830016 rfl
  have hInt18 : (5689615456769756044452167298117746250511241 : Int) * 1099511627776 < ((995885980067 : Int)+1) * 6281641149189524899429840134538224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3683581065957996664641243624581974704169983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P02LogArgument / pow2z q11EdgeS001G025082P02LogK)) = N3.frac (995885980067) 1099511627776 := root129_rdn_cert (995885980067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P02LogDown = N3.frac (995885980067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995885980067 : Int) * 1099511627776 = (995885980067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P02LogArgument / pow2z q11EdgeS001G025082P02LogK)) = q11EdgeS001G025082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P02LogUp_exact : rup (q11EdgeS001G025082P02LogArgument / pow2z q11EdgeS001G025082P02LogK) = q11EdgeS001G025082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogArgument = N3.frac (5689615456769756044452167298117746250511241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5689615456769756044452167298117746250511241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (5689615456769756044452167298117746250511241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P02LogArgument / pow2z q11EdgeS001G025082P02LogK) = N3.frac (5689615456769756044452167298117746250511241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6281641149189524899429840134538224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995885980068 : Int)-1) * 6281641149189524899429840134538224100000000 < (5689615456769756044452167298117746250511241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2598060083231528234788596509956249395830015 rfl
  have hInt18 : (5689615456769756044452167298117746250511241 : Int) * 1099511627776 ≤ (995885980068 : Int) * 6281641149189524899429840134538224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3683581065957996664641243624581974704169984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P02LogArgument / pow2z q11EdgeS001G025082P02LogK)) = N3.frac (995885980068) 1099511627776 := root129_rup_cert (995885980068 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P02LogUp = N3.frac (248971495017) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995885980068 : Int) * 274877906944 = (248971495017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P02LogArgument / pow2z q11EdgeS001G025082P02LogK)) = q11EdgeS001G025082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P02LogY_exact : logCoordinate q11EdgeS001G025082P02LogDown = q11EdgeS001G025082P02LogY := by
  have hBridge1 : q11EdgeS001G025082P02LogDown = N3.frac (995885980067) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((995885980067 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-103625647709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P02LogDown - (1 : Rat)) = N3.frac (-103625647709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((995885980067 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2095397607843 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P02LogDown + (1 : Rat)) = N3.frac (2095397607843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-103625647709 : Int) * 1099511627776 * (2095397607843 : Int) = (-103625647709 : Int) * 1099511627776 * (2095397607843 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P02LogDown - (1 : Rat)) / (q11EdgeS001G025082P02LogDown + (1 : Rat))) = N3.frac (-103625647709) (2095397607843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P02LogDown = ((q11EdgeS001G025082P02LogDown - (1 : Rat)) / (q11EdgeS001G025082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P02LogDown = N3.frac (-103625647709) (2095397607843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt23 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-103625647709 : Int) * 2095397607843 = (-103625647709 : Int) * 2095397607843 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P02LogDown = q11EdgeS001G025082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P02LogH0 : Rat := ((628752309223484561381722200170573757408376823041736399743536749422560227207708001015464806978895527341754663526086401430839788 : Rat) / 628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865)
def q11EdgeS001G025082P02LogH1 : Rat := ((47764909778872608689170398224634671848013001521214456029196318861671718589612085024590003852211621483 : Rat) / 143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385)
def q11EdgeS001G025082P02LogH2 : Rat := ((6529032766577117719528225693702440684824850589016053208329397127548983070048 : Rat) / 32588126400468881591871659712655269970724118021384005821062065797752809747865)
def q11EdgeS001G025082P02LogH3 : Rat := ((212464043410373688847596774876266532647761293067495 : Rat) / 1484418985477513432104810718987101403707589104384477)
def q11EdgeS001G025082P02LogH4 : Rat := ((5377138550918202550975252 : Rat) / 48297602484495834966239139)
def q11EdgeS001G025082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P02LogP1 : Rat := ((10738274863109776948681 : Rat) / 4390691134954166815112649)
def q11EdgeS001G025082P02LogP2 : Rat := ((115310547035695298866128097589867710907639761 : Rat) / 19278168642565109507854684662170148100098559797201)
def q11EdgeS001G025082P02LogP3 : Rat := ((1238236348684844431545731311986067225193154027691514656974132105241 : Rat) / 84644484157062030108757557695208493430452254600997417717044326747409895449)
def q11EdgeS001G025082P02LogP4 : Rat := ((13296522257671297876437575771456260654260315517214042699391810284348509475844555748137121 : Rat) / 371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401)
def q11EdgeS001G025082P02LogP5 : Rat := ((142781710726331358544651056220834948722182682887427292650035815701988159103475513027871635516985915293368087401 : Rat) / 1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249)
def q11EdgeS001G025082P02LogP6 : Rat := ((1533229255204375640199656564904948876581115318112807070309664258607721898257624845614794896425148675174625503271505182653262699668081 : Rat) / 7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601)
theorem q11EdgeS001G025082P02LogH6_exact : hsum (q11EdgeS001G025082P02LogY ^ 2) 6 0 = q11EdgeS001G025082P02LogH6 := by
  have hBridge1 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt2 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge6 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge8 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P02LogH5_exact : hsum (q11EdgeS001G025082P02LogY ^ 2) 5 1 = q11EdgeS001G025082P02LogH5 := by
  have hBridge1 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt2 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge6 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge8 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10738274863109776948681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4390691134954166815112649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH6)) = q11EdgeS001G025082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 5 0 q11EdgeS001G025082P02LogH6 q11EdgeS001G025082P02LogH5 q11EdgeS001G025082P02LogH6_exact hBridge32
theorem q11EdgeS001G025082P02LogH4_exact : hsum (q11EdgeS001G025082P02LogY ^ 2) 4 2 = q11EdgeS001G025082P02LogH4 := by
  have hBridge1 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt2 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge6 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge8 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogH4 = N3.frac (5377138550918202550975252) (48297602484495834966239139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48297602484495834966239139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10738274863109776948681 : Int) * (1 : Int) * (48297602484495834966239139 : Int) = (10738274863109776948681 : Int) * 4390691134954166815112649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH5) = N3.frac (10738274863109776948681) (48297602484495834966239139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48297602484495834966239139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48297602484495834966239139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48297602484495834966239139 + (10738274863109776948681 : Int) * 9) * (48297602484495834966239139 : Int) = (5377138550918202550975252 : Int) * 9 * 48297602484495834966239139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH5)) = N3.frac (5377138550918202550975252) (48297602484495834966239139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48297602484495834966239139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48297602484495834966239139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5377138550918202550975252 : Int) * 48297602484495834966239139 = (5377138550918202550975252 : Int) * 48297602484495834966239139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH5)) = q11EdgeS001G025082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 4 1 q11EdgeS001G025082P02LogH5 q11EdgeS001G025082P02LogH4 q11EdgeS001G025082P02LogH5_exact hBridge32
theorem q11EdgeS001G025082P02LogH3_exact : hsum (q11EdgeS001G025082P02LogY ^ 2) 3 3 = q11EdgeS001G025082P02LogH3 := by
  have hBridge1 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt2 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge6 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge8 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogH3 = N3.frac (212464043410373688847596774876266532647761293067495) (1484418985477513432104810718987101403707589104384477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P02LogH4 = N3.frac (5377138550918202550975252) (48297602484495834966239139) := rfl
  have hInt19 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48297602484495834966239139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212059855068216204586401531283871629101084157769211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10738274863109776948681 : Int) * (5377138550918202550975252 : Int) * (212059855068216204586401531283871629101084157769211 : Int) = (57741191736783465885034798913557649525305042612 : Int) * 4390691134954166815112649 * 48297602484495834966239139 := rfl
  have hBridge23 : ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH4) = N3.frac (57741191736783465885034798913557649525305042612) (212059855068216204586401531283871629101084157769211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212059855068216204586401531283871629101084157769211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1484418985477513432104810718987101403707589104384477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212059855068216204586401531283871629101084157769211 + (57741191736783465885034798913557649525305042612 : Int) * 7) * (1484418985477513432104810718987101403707589104384477 : Int) = (212464043410373688847596774876266532647761293067495 : Int) * 7 * 212059855068216204586401531283871629101084157769211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH4)) = N3.frac (212464043410373688847596774876266532647761293067495) (1484418985477513432104810718987101403707589104384477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1484418985477513432104810718987101403707589104384477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1484418985477513432104810718987101403707589104384477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212464043410373688847596774876266532647761293067495 : Int) * 1484418985477513432104810718987101403707589104384477 = (212464043410373688847596774876266532647761293067495 : Int) * 1484418985477513432104810718987101403707589104384477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH4)) = q11EdgeS001G025082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 3 2 q11EdgeS001G025082P02LogH4 q11EdgeS001G025082P02LogH3 q11EdgeS001G025082P02LogH4_exact hBridge32
theorem q11EdgeS001G025082P02LogH2_exact : hsum (q11EdgeS001G025082P02LogY ^ 2) 2 4 = q11EdgeS001G025082P02LogH2 := by
  have hBridge1 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt2 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge6 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge8 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogH2 = N3.frac (6529032766577117719528225693702440684824850589016053208329397127548983070048) (32588126400468881591871659712655269970724118021384005821062065797752809747865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P02LogH3 = N3.frac (212464043410373688847596774876266532647761293067495) (1484418985477513432104810718987101403707589104384477) := rfl
  have hInt19 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1484418985477513432104810718987101403707589104384477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6517625280093776318374331942531053994144823604276801164212413159550561949573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10738274863109776948681 : Int) * (212464043410373688847596774876266532647761293067495 : Int) * (6517625280093776318374331942531053994144823604276801164212413159550561949573 : Int) = (2281497296668280230778750234277338136005396947850408823396793599684224095 : Int) * 4390691134954166815112649 * 1484418985477513432104810718987101403707589104384477 := rfl
  have hBridge23 : ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH3) = N3.frac (2281497296668280230778750234277338136005396947850408823396793599684224095) (6517625280093776318374331942531053994144823604276801164212413159550561949573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6517625280093776318374331942531053994144823604276801164212413159550561949573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32588126400468881591871659712655269970724118021384005821062065797752809747865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6517625280093776318374331942531053994144823604276801164212413159550561949573 + (2281497296668280230778750234277338136005396947850408823396793599684224095 : Int) * 5) * (32588126400468881591871659712655269970724118021384005821062065797752809747865 : Int) = (6529032766577117719528225693702440684824850589016053208329397127548983070048 : Int) * 5 * 6517625280093776318374331942531053994144823604276801164212413159550561949573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH3)) = N3.frac (6529032766577117719528225693702440684824850589016053208329397127548983070048) (32588126400468881591871659712655269970724118021384005821062065797752809747865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32588126400468881591871659712655269970724118021384005821062065797752809747865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32588126400468881591871659712655269970724118021384005821062065797752809747865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6529032766577117719528225693702440684824850589016053208329397127548983070048 : Int) * 32588126400468881591871659712655269970724118021384005821062065797752809747865 = (6529032766577117719528225693702440684824850589016053208329397127548983070048 : Int) * 32588126400468881591871659712655269970724118021384005821062065797752809747865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH3)) = q11EdgeS001G025082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 2 3 q11EdgeS001G025082P02LogH3 q11EdgeS001G025082P02LogH2 q11EdgeS001G025082P02LogH3_exact hBridge32
theorem q11EdgeS001G025082P02LogH1_exact : hsum (q11EdgeS001G025082P02LogY ^ 2) 1 5 = q11EdgeS001G025082P02LogH1 := by
  have hBridge1 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt2 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge6 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge8 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogH1 = N3.frac (47764909778872608689170398224634671848013001521214456029196318861671718589612085024590003852211621483) (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P02LogH2 = N3.frac (6529032766577117719528225693702440684824850589016053208329397127548983070048) (32588126400468881591871659712655269970724118021384005821062065797752809747865) := rfl
  have hInt19 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32588126400468881591871659712655269970724118021384005821062065797752809747865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10738274863109776948681 : Int) * (6529032766577117719528225693702440684824850589016053208329397127548983070048 : Int) * (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 : Int) = (70110548437755147053554933889601201991111757093704292189057975294039591332523620129218397124206688 : Int) * 4390691134954166815112649 * 32588126400468881591871659712655269970724118021384005821062065797752809747865 := rfl
  have hBridge23 : ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH2) = N3.frac (70110548437755147053554933889601201991111757093704292189057975294039591332523620129218397124206688) (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 + (70110548437755147053554933889601201991111757093704292189057975294039591332523620129218397124206688 : Int) * 3) * (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 : Int) = (47764909778872608689170398224634671848013001521214456029196318861671718589612085024590003852211621483 : Int) * 3 * 143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH2)) = N3.frac (47764909778872608689170398224634671848013001521214456029196318861671718589612085024590003852211621483) (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47764909778872608689170398224634671848013001521214456029196318861671718589612085024590003852211621483 : Int) * 143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 = (47764909778872608689170398224634671848013001521214456029196318861671718589612085024590003852211621483 : Int) * 143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH2)) = q11EdgeS001G025082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 1 4 q11EdgeS001G025082P02LogH2 q11EdgeS001G025082P02LogH1 q11EdgeS001G025082P02LogH2_exact hBridge32
theorem q11EdgeS001G025082P02LogH0_exact : hsum (q11EdgeS001G025082P02LogY ^ 2) 0 6 = q11EdgeS001G025082P02LogH0 := by
  have hBridge1 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt2 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge6 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge8 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P02LogH0 = N3.frac (628752309223484561381722200170573757408376823041736399743536749422560227207708001015464806978895527341754663526086401430839788) (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P02LogH1 = N3.frac (47764909778872608689170398224634671848013001521214456029196318861671718589612085024590003852211621483) (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385) := rfl
  have hInt19 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10738274863109776948681 : Int) * (47764909778872608689170398224634671848013001521214456029196318861671718589612085024590003852211621483 : Int) * (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 : Int) = (512912730017174108415701761001401977550141824613870553110352759196734605222193114130054494804719047403319509308891088113923 : Int) * 4390691134954166815112649 * 143084397691304560626350529872235211938065669292362255211021782659133036994838684213382356365262244385 := rfl
  have hBridge23 : ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH1) = N3.frac (512912730017174108415701761001401977550141824613870553110352759196734605222193114130054494804719047403319509308891088113923) (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 + (512912730017174108415701761001401977550141824613870553110352759196734605222193114130054494804719047403319509308891088113923 : Int) * 1) * (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 : Int) = (628752309223484561381722200170573757408376823041736399743536749422560227207708001015464806978895527341754663526086401430839788 : Int) * 1 * 628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH1)) = N3.frac (628752309223484561381722200170573757408376823041736399743536749422560227207708001015464806978895527341754663526086401430839788) (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (628752309223484561381722200170573757408376823041736399743536749422560227207708001015464806978895527341754663526086401430839788 : Int) * 628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 = (628752309223484561381722200170573757408376823041736399743536749422560227207708001015464806978895527341754663526086401430839788 : Int) * 628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P02LogY ^ 2) * q11EdgeS001G025082P02LogH1)) = q11EdgeS001G025082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 0 5 q11EdgeS001G025082P02LogH1 q11EdgeS001G025082P02LogH0 q11EdgeS001G025082P02LogH1_exact hBridge32
theorem q11EdgeS001G025082P02LogP0_exact : (q11EdgeS001G025082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P02LogP0 := by
  have hBridge1 : q11EdgeS001G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P02LogP1_exact : (q11EdgeS001G025082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P02LogP1 := by
  have hBridge1 : q11EdgeS001G025082P02LogP1 = N3.frac (10738274863109776948681) (4390691134954166815112649) := rfl
  have hBridge2 : q11EdgeS001G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt4 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge8 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge10 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10738274863109776948681 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 1 * 4390691134954166815112649 := rfl
  have hBridge15 : (q11EdgeS001G025082P02LogP0 * (q11EdgeS001G025082P02LogY ^ 2)) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10738274863109776948681 : Int) * 4390691134954166815112649 = (10738274863109776948681 : Int) * 4390691134954166815112649 := rfl
  have hBridge19 : (q11EdgeS001G025082P02LogP0 * (q11EdgeS001G025082P02LogY ^ 2)) = q11EdgeS001G025082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 0 q11EdgeS001G025082P02LogP0 q11EdgeS001G025082P02LogP1 q11EdgeS001G025082P02LogP0_exact hBridge19
theorem q11EdgeS001G025082P02LogP2_exact : (q11EdgeS001G025082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P02LogP2 := by
  have hBridge1 : q11EdgeS001G025082P02LogP2 = N3.frac (115310547035695298866128097589867710907639761) (19278168642565109507854684662170148100098559797201) := rfl
  have hBridge2 : q11EdgeS001G025082P02LogP1 = N3.frac (10738274863109776948681) (4390691134954166815112649) := rfl
  have hBridge3 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt4 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge8 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge10 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge9.trans hBridge8
  have hInt11 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19278168642565109507854684662170148100098559797201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10738274863109776948681 : Int) * (10738274863109776948681 : Int) * (19278168642565109507854684662170148100098559797201 : Int) = (115310547035695298866128097589867710907639761 : Int) * 4390691134954166815112649 * 4390691134954166815112649 := rfl
  have hBridge15 : (q11EdgeS001G025082P02LogP1 * (q11EdgeS001G025082P02LogY ^ 2)) = N3.frac (115310547035695298866128097589867710907639761) (19278168642565109507854684662170148100098559797201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19278168642565109507854684662170148100098559797201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19278168642565109507854684662170148100098559797201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115310547035695298866128097589867710907639761 : Int) * 19278168642565109507854684662170148100098559797201 = (115310547035695298866128097589867710907639761 : Int) * 19278168642565109507854684662170148100098559797201 := rfl
  have hBridge19 : (q11EdgeS001G025082P02LogP1 * (q11EdgeS001G025082P02LogY ^ 2)) = q11EdgeS001G025082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 1 q11EdgeS001G025082P02LogP1 q11EdgeS001G025082P02LogP2 q11EdgeS001G025082P02LogP1_exact hBridge19
theorem q11EdgeS001G025082P02LogP3_exact : (q11EdgeS001G025082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P02LogP3 := by
  have hBridge1 : q11EdgeS001G025082P02LogP3 = N3.frac (1238236348684844431545731311986067225193154027691514656974132105241) (84644484157062030108757557695208493430452254600997417717044326747409895449) := rfl
  have hBridge2 : q11EdgeS001G025082P02LogP2 = N3.frac (115310547035695298866128097589867710907639761) (19278168642565109507854684662170148100098559797201) := rfl
  have hBridge3 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt4 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge8 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge10 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge9.trans hBridge8
  have hInt11 : (19278168642565109507854684662170148100098559797201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84644484157062030108757557695208493430452254600997417717044326747409895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115310547035695298866128097589867710907639761 : Int) * (10738274863109776948681 : Int) * (84644484157062030108757557695208493430452254600997417717044326747409895449 : Int) = (1238236348684844431545731311986067225193154027691514656974132105241 : Int) * 19278168642565109507854684662170148100098559797201 * 4390691134954166815112649 := rfl
  have hBridge15 : (q11EdgeS001G025082P02LogP2 * (q11EdgeS001G025082P02LogY ^ 2)) = N3.frac (1238236348684844431545731311986067225193154027691514656974132105241) (84644484157062030108757557695208493430452254600997417717044326747409895449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84644484157062030108757557695208493430452254600997417717044326747409895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84644484157062030108757557695208493430452254600997417717044326747409895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1238236348684844431545731311986067225193154027691514656974132105241 : Int) * 84644484157062030108757557695208493430452254600997417717044326747409895449 = (1238236348684844431545731311986067225193154027691514656974132105241 : Int) * 84644484157062030108757557695208493430452254600997417717044326747409895449 := rfl
  have hBridge19 : (q11EdgeS001G025082P02LogP2 * (q11EdgeS001G025082P02LogY ^ 2)) = q11EdgeS001G025082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 2 q11EdgeS001G025082P02LogP2 q11EdgeS001G025082P02LogP3 q11EdgeS001G025082P02LogP2_exact hBridge19
theorem q11EdgeS001G025082P02LogP4_exact : (q11EdgeS001G025082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P02LogP4 := by
  have hBridge1 : q11EdgeS001G025082P02LogP4 = N3.frac (13296522257671297876437575771456260654260315517214042699391810284348509475844555748137121) (371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401) := rfl
  have hBridge2 : q11EdgeS001G025082P02LogP3 = N3.frac (1238236348684844431545731311986067225193154027691514656974132105241) (84644484157062030108757557695208493430452254600997417717044326747409895449) := rfl
  have hBridge3 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt4 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge8 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge10 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge9.trans hBridge8
  have hInt11 : (84644484157062030108757557695208493430452254600997417717044326747409895449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1238236348684844431545731311986067225193154027691514656974132105241 : Int) * (10738274863109776948681 : Int) * (371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401 : Int) = (13296522257671297876437575771456260654260315517214042699391810284348509475844555748137121 : Int) * 84644484157062030108757557695208493430452254600997417717044326747409895449 * 4390691134954166815112649 := rfl
  have hBridge15 : (q11EdgeS001G025082P02LogP3 * (q11EdgeS001G025082P02LogY ^ 2)) = N3.frac (13296522257671297876437575771456260654260315517214042699391810284348509475844555748137121) (371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13296522257671297876437575771456260654260315517214042699391810284348509475844555748137121 : Int) * 371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401 = (13296522257671297876437575771456260654260315517214042699391810284348509475844555748137121 : Int) * 371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401 := rfl
  have hBridge19 : (q11EdgeS001G025082P02LogP3 * (q11EdgeS001G025082P02LogY ^ 2)) = q11EdgeS001G025082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 3 q11EdgeS001G025082P02LogP3 q11EdgeS001G025082P02LogP4 q11EdgeS001G025082P02LogP3_exact hBridge19
theorem q11EdgeS001G025082P02LogP5_exact : (q11EdgeS001G025082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P02LogP5 := by
  have hBridge1 : q11EdgeS001G025082P02LogP5 = N3.frac (142781710726331358544651056220834948722182682887427292650035815701988159103475513027871635516985915293368087401) (1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249) := rfl
  have hBridge2 : q11EdgeS001G025082P02LogP4 = N3.frac (13296522257671297876437575771456260654260315517214042699391810284348509475844555748137121) (371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401) := rfl
  have hBridge3 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt4 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge8 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge10 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge9.trans hBridge8
  have hInt11 : (371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13296522257671297876437575771456260654260315517214042699391810284348509475844555748137121 : Int) * (10738274863109776948681 : Int) * (1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249 : Int) = (142781710726331358544651056220834948722182682887427292650035815701988159103475513027871635516985915293368087401 : Int) * 371647786211180676951559817849961589449521218941200662885770864049696199986593984969824302247434401 * 4390691134954166815112649 := rfl
  have hBridge15 : (q11EdgeS001G025082P02LogP4 * (q11EdgeS001G025082P02LogY ^ 2)) = N3.frac (142781710726331358544651056220834948722182682887427292650035815701988159103475513027871635516985915293368087401) (1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142781710726331358544651056220834948722182682887427292650035815701988159103475513027871635516985915293368087401 : Int) * 1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249 = (142781710726331358544651056220834948722182682887427292650035815701988159103475513027871635516985915293368087401 : Int) * 1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249 := rfl
  have hBridge19 : (q11EdgeS001G025082P02LogP4 * (q11EdgeS001G025082P02LogY ^ 2)) = q11EdgeS001G025082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 4 q11EdgeS001G025082P02LogP4 q11EdgeS001G025082P02LogP5 q11EdgeS001G025082P02LogP4_exact hBridge19
theorem q11EdgeS001G025082P02LogP6_exact : (q11EdgeS001G025082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P02LogP6 := by
  have hBridge1 : q11EdgeS001G025082P02LogP6 = N3.frac (1533229255204375640199656564904948876581115318112807070309664258607721898257624845614794896425148675174625503271505182653262699668081) (7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601) := rfl
  have hBridge2 : q11EdgeS001G025082P02LogP5 = N3.frac (142781710726331358544651056220834948722182682887427292650035815701988159103475513027871635516985915293368087401) (1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249) := rfl
  have hBridge3 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hInt4 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge8 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge10 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge9.trans hBridge8
  have hInt11 : (1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142781710726331358544651056220834948722182682887427292650035815701988159103475513027871635516985915293368087401 : Int) * (10738274863109776948681 : Int) * (7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601 : Int) = (1533229255204375640199656564904948876581115318112807070309664258607721898257624845614794896425148675174625503271505182653262699668081 : Int) * 1631790640242772434476120775089798325794355016148370205689419212112632448318144955587882473984651450115198296147474052838249 * 4390691134954166815112649 := rfl
  have hBridge15 : (q11EdgeS001G025082P02LogP5 * (q11EdgeS001G025082P02LogY ^ 2)) = N3.frac (1533229255204375640199656564904948876581115318112807070309664258607721898257624845614794896425148675174625503271505182653262699668081) (7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1533229255204375640199656564904948876581115318112807070309664258607721898257624845614794896425148675174625503271505182653262699668081 : Int) * 7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601 = (1533229255204375640199656564904948876581115318112807070309664258607721898257624845614794896425148675174625503271505182653262699668081 : Int) * 7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601 := rfl
  have hBridge19 : (q11EdgeS001G025082P02LogP5 * (q11EdgeS001G025082P02LogY ^ 2)) = q11EdgeS001G025082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02LogY ^ 2) 5 q11EdgeS001G025082P02LogP5 q11EdgeS001G025082P02LogP6 q11EdgeS001G025082P02LogP5_exact hBridge19
def q11EdgeS001G025082P02LogPositive : QI := ⟨((1415407639369 : Rat) / 1099511627776), ((1415407639371 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082P02LogPositive_exact : logPos q11EdgeS001G025082P02LogArgument q11EdgeS001G025082P02LogK = q11EdgeS001G025082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P02LogArgument q11EdgeS001G025082P02LogK q11EdgeS001G025082P02LogDown q11EdgeS001G025082P02LogUp q11EdgeS001G025082P02LogY q11EdgeS001G025082P02LogH0 q11EdgeS001G025082P02LogP6 q11EdgeS001G025082P02LogPositive
    q11EdgeS001G025082P02LogDown_exact q11EdgeS001G025082P02LogUp_exact q11EdgeS001G025082P02LogY_exact q11EdgeS001G025082P02LogH0_exact q11EdgeS001G025082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P02LogDown = N3.frac (995885980067) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P02LogUp = N3.frac (248971495017) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G025082P02LogY = N3.frac (-103625647709) (2095397607843) := rfl
  have hBridge7 : q11EdgeS001G025082P02LogH0 = N3.frac (628752309223484561381722200170573757408376823041736399743536749422560227207708001015464806978895527341754663526086401430839788) (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865) := rfl
  have hBridge8 : q11EdgeS001G025082P02LogP6 = N3.frac (1533229255204375640199656564904948876581115318112807070309664258607721898257624845614794896425148675174625503271505182653262699668081) (7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (995885980067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995885980066 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2095397607843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095397607842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-103625647709 : Int) * 1 < (0 : Int) * 2095397607843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103625647708 rfl
  have hBridge16 : q11EdgeS001G025082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082P02LogY) = N3.frac (103625647709) (2095397607843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-103625647709) (2095397607843))
  have hInt18 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-103625647709 : Int) * (628752309223484561381722200170573757408376823041736399743536749422560227207708001015464806978895527341754663526086401430839788 : Int) * (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 : Int) = (-65154865291813042507142730986580255893600885510043609963465737145357235281460946082569170348882712514232446008462061166167757399308245692 : Int) * 2095397607843 * 628239396493467387273306498409572355430826681217122529190426396663363492602485807901334752484090808294351344016777510342725865 := rfl
  have hBridge22 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0) = N3.frac (-65154865291813042507142730986580255893600885510043609963465737145357235281460946082569170348882712514232446008462061166167757399308245692) (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65154865291813042507142730986580255893600885510043609963465737145357235281460946082569170348882712514232446008462061166167757399308245692 : Int) * (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 : Int) = (-130309730583626085014285461973160511787201771020087219926931474290714470562921892165138340697765425028464892016924122332335514798616491384 : Int) * 1 * 1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) = N3.frac (-130309730583626085014285461973160511787201771020087219926931474290714470562921892165138340697765425028464892016924122332335514798616491384) (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15012871559179750697644323170631078435403286188474263899421051377574034661668324534111824422145449623938625083163457213170281357085705881803355744179072437286643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103625647709 : Int) * (1533229255204375640199656564904948876581115318112807070309664258607721898257624845614794896425148675174625503271505182653262699668081 : Int) * (15012871559179750697644323170631078435403286188474263899421051377574034661668324534111824422145449623938625083163457213170281357085705881803355744179072437286643 : Int) = (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429 : Int) * 2095397607843 * 7164688698215125013764976006306569988407382813359698653010261557049866464353219577129191748010591757999319043400067822824436480538896563085110911601 := rfl
  have hBridge32 : ((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) = N3.frac (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429) (15012871559179750697644323170631078435403286188474263899421051377574034661668324534111824422145449623938625083163457213170281357085705881803355744179072437286643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2095397607843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-103625647709 : Int) * (-103625647709 : Int) * (4390691134954166815112649 : Int) = (10738274863109776948681 : Int) * 2095397607843 * 2095397607843 := rfl
  have hBridge37 : (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) = N3.frac (10738274863109776948681) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082P02LogY ^ 2) = (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogY) := pow_two q11EdgeS001G025082P02LogY
  have hBridge39 : (q11EdgeS001G025082P02LogY ^ 2) = N3.frac (10738274863109776948681) (4390691134954166815112649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4390691134954166815112649 - (10738274863109776948681 : Int) * 1) * (4390691134954166815112649 : Int) = (4379952860091057038163968 : Int) * 1 * 4390691134954166815112649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2)) = N3.frac (4379952860091057038163968) (4390691134954166815112649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15012871559179750697644323170631078435403286188474263899421051377574034661668324534111824422145449623938625083163457213170281357085705881803355744179072437286643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4390691134954166815112649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14976154710662753281666351476954411986199655454225922030583770337112523322025121699069357417069908789717453563508440781673988153851712702534217372575043709566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4379952860091057038163968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429 : Int) * 4390691134954166815112649 * (14976154710662753281666351476954411986199655454225922030583770337112523322025121699069357417069908789717453563508440781673988153851712702534217372575043709566976 : Int) = (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429 : Int) * 15012871559179750697644323170631078435403286188474263899421051377574034661668324534111824422145449623938625083163457213170281357085705881803355744179072437286643 * (4379952860091057038163968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))) = N3.frac (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429) (14976154710662753281666351476954411986199655454225922030583770337112523322025121699069357417069908789717453563508440781673988153851712702534217372575043709566976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14976154710662753281666351476954411986199655454225922030583770337112523322025121699069357417069908789717453563508440781673988153851712702534217372575043709566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429 : Int) * (7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488 : Int) = (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429 : Int) * 1 * 14976154710662753281666351476954411986199655454225922030583770337112523322025121699069357417069908789717453563508440781673988153851712702534217372575043709566976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2)))) = N3.frac (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429) (7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G025082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G025082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G025082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((248971495017 : Int) * 1099511627776 - (995885980067 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G025082P02LogUp - q11EdgeS001G025082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995885980067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (995885980067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (995885980067 : Int) = (1 : Int) * 1099511627776 * (995885980067 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082P02LogUp - q11EdgeS001G025082P02LogDown) / q11EdgeS001G025082P02LogDown) = N3.frac (1) (995885980067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (262082707436598182429161150846702209758493970448953635535215980899469158135439629733713754798723403820055437361397713679294792692404972294348804020063264917422080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-130309730583626085014285461973160511787201771020087219926931474290714470562921892165138340697765425028464892016924122332335514798616491384 : Int) * 7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488 - (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429 : Int) * 1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195) * (262082707436598182429161150846702209758493970448953635535215980899469158135439629733713754798723403820055437361397713679294792692404972294348804020063264917422080 : Int) = (-25943203507611285485402539289803364241300422921899932831139161214526696366610909206381881595673795204987238273005651645675444048254522778763159630213657807731911 : Int) * 1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 * 7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) = N3.frac (-25943203507611285485402539289803364241300422921899932831139161214526696366610909206381881595673795204987238273005651645675444048254522778763159630213657807731911) (262082707436598182429161150846702209758493970448953635535215980899469158135439629733713754798723403820055437361397713679294792692404972294348804020063264917422080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (262082707436598182429161150846702209758493970448953635535215980899469158135439629733713754798723403820055437361397713679294792692404972294348804020063264917422080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24994154685649698489109149059934826827859303517241824677964780893275180638832056973811507682678547269826453910960933082513312596550461987910156633383108608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-25943203507611285485402539289803364241300422921899932831139161214526696366610909206381881595673795204987238273005651645675444048254522778763159630213657807731911 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 262082707436598182429161150846702209758493970448953635535215980899469158135439629733713754798723403820055437361397713679294792692404972294348804020063264917422080) * (24994154685649698489109149059934826827859303517241824677964780893275180638832056973811507682678547269826453910960933082513312596550461987910156633383108608000000000000000000000 : Int) = (32175119014623527318883588409469799073759240261082291247059128779943680019364357477221325975928870983630958485190777194182203818711652522073745030403354656749021620146855838697 : Int) * 262082707436598182429161150846702209758493970448953635535215980899469158135439629733713754798723403820055437361397713679294792692404972294348804020063264917422080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) + ((q11EdgeS001G025082P02LogK : Rat) * L2.lo)) = N3.frac (32175119014623527318883588409469799073759240261082291247059128779943680019364357477221325975928870983630958485190777194182203818711652522073745030403354656749021620146855838697) (24994154685649698489109149059934826827859303517241824677964780893275180638832056973811507682678547269826453910960933082513312596550461987910156633383108608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-130309730583626085014285461973160511787201771020087219926931474290714470562921892165138340697765425028464892016924122332335514798616491384 : Int) * 7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488 + (158881874656941084886630949617629325355249976317061212188993662000552460255889373174764249455243600101593816458019823035794698415234832938076429 : Int) * 1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195) * (87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360 : Int) = (-8647734502537091454557104434642474059044649895949052654546939673413947712351523055903221227805890990496592135317881511369430662288970091044756854591784047460627 : Int) * 1316411328565141565669021699216364597622377177482297287357441410985574099357626388391814068521926381614768109262127546029708968596922959195 * 7488077355331376640833175738477205993099827727112961015291885168556261661012560849534678708534954394858726781754220390836994076925856351267108686287521854783488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) = N3.frac (-8647734502537091454557104434642474059044649895949052654546939673413947712351523055903221227805890990496592135317881511369430662288970091044756854591784047460627) (87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995885980067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8647734502537091454557104434642474059044649895949052654546939673413947712351523055903221227805890990496592135317881511369430662288970091044756854591784047460627 : Int) * 995885980067 + (1 : Int) * 87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360) * (87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360 : Int) = (-8647734502449369662878715006198799922865083198836999370318079482877806522573383735513004928032537325202405439669609302692123045294785019886117531580307606454547 : Int) * 87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360 * 995885980067 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) + ((q11EdgeS001G025082P02LogUp - q11EdgeS001G025082P02LogDown) / q11EdgeS001G025082P02LogDown)) = N3.frac (-8647734502449369662878715006198799922865083198836999370318079482877806522573383735513004928032537325202405439669609302692123045294785019886117531580307606454547) (87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8331384895216566163036383019978275609286434505747274892654926964425060212944018991270502560892849089942151303653644360837770865516820662636718877794369536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8647734502449369662878715006198799922865083198836999370318079482877806522573383735513004928032537325202405439669609302692123045294785019886117531580307606454547 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360) * (8331384895216566163036383019978275609286434505747274892654926964425060212944018991270502560892849089942151303653644360837770865516820662636718877794369536000000000000000000000 : Int) = (10725039671549541928499454996953398423933194058326994114127624540404428681367594242794993597450351101371943432784662705005237938600758256795355139123911064736353192383805008221 : Int) * 87360902478866060809720383615567403252831323482984545178405326966489719378479876577904584932907801273351812453799237893098264230801657431449601340021088305807360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) + ((q11EdgeS001G025082P02LogUp - q11EdgeS001G025082P02LogDown) / q11EdgeS001G025082P02LogDown)) + ((q11EdgeS001G025082P02LogK : Rat) * L2.hi)) = N3.frac (10725039671549541928499454996953398423933194058326994114127624540404428681367594242794993597450351101371943432784662705005237938600758256795355139123911064736353192383805008221) (8331384895216566163036383019978275609286434505747274892654926964425060212944018991270502560892849089942151303653644360837770865516820662636718877794369536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24994154685649698489109149059934826827859303517241824677964780893275180638832056973811507682678547269826453910960933082513312596550461987910156633383108608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415407639369 : Int) * 24994154685649698489109149059934826827859303517241824677964780893275180638832056973811507682678547269826453910960933082513312596550461987910156633383108608000000000000000000000 ≤ (32175119014623527318883588409469799073759240261082291247059128779943680019364357477221325975928870983630958485190777194182203818711652522073745030403354656749021620146855838697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16173671675912688445446855290532031979935415189400502284345964768656756070917021707814606762628402497698613976068682042790976929917351375360953444922917511086219374148160847872 rfl
  have hInt115 : (32175119014623527318883588409469799073759240261082291247059128779943680019364357477221325975928870983630958485190777194182203818711652522073745030403354656749021620146855838697 : Int) * 1099511627776 < ((1415407639369 : Int)+1) * 24994154685649698489109149059934826827859303517241824677964780893275180638832056973811507682678547269826453910960933082513312596550461987910156633383108608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8820483009737010043662293769402794847923888327841322393618816124618424567915035265996900920050144772127839934892251039722335666633110612549203188460191096913780625851839152127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) + ((q11EdgeS001G025082P02LogK : Rat) * L2.lo))) = N3.frac (1415407639369) 1099511627776 := root129_rdn_cert (1415407639369 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8331384895216566163036383019978275609286434505747274892654926964425060212944018991270502560892849089942151303653644360837770865516820662636718877794369536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415407639371 : Int)-1) * 8331384895216566163036383019978275609286434505747274892654926964425060212944018991270502560892849089942151303653644360837770865516820662636718877794369536000000000000000000000 < (10725039671549541928499454996953398423933194058326994114127624540404428681367594242794993597450351101371943432784662705005237938600758256795355139123911064736353192383805008221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6258524290852527098485593090498401406141732082455249911602815536581349317978903369246412903506724033884914396526732182985585586655715632894300124522778519971530329652771946495 rfl
  have hInt119 : (10725039671549541928499454996953398423933194058326994114127624540404428681367594242794993597450351101371943432784662705005237938600758256795355139123911064736353192383805008221 : Int) * 1099511627776 ≤ (1415407639371 : Int) * 8331384895216566163036383019978275609286434505747274892654926964425060212944018991270502560892849089942151303653644360837770865516820662636718877794369536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2072860604364039064550789929479874203144702423292024981052111427843710894965115622024089657386125056057236907126912177852185278861105029742418753271591016028469670347228053504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) + ((q11EdgeS001G025082P02LogUp - q11EdgeS001G025082P02LogDown) / q11EdgeS001G025082P02LogDown)) + ((q11EdgeS001G025082P02LogK : Rat) * L2.hi))) = N3.frac (1415407639371) 1099511627776 := root129_rup_cert (1415407639371 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082P02LogPositive.lo = N3.frac (1415407639369) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G025082P02LogPositive.hi = N3.frac (1415407639371) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415407639369 : Int) * 1099511627776 = (1415407639369 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) + ((q11EdgeS001G025082P02LogK : Rat) * L2.lo))) = q11EdgeS001G025082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415407639371 : Int) * 1099511627776 = (1415407639371 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082P02LogY * q11EdgeS001G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P02LogY) * q11EdgeS001G025082P02LogP6) / ((1 : Rat) - (q11EdgeS001G025082P02LogY ^ 2))))) + ((q11EdgeS001G025082P02LogUp - q11EdgeS001G025082P02LogDown) / q11EdgeS001G025082P02LogDown)) + ((q11EdgeS001G025082P02LogK : Rat) * L2.hi))) = q11EdgeS001G025082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082P02LogValue : QI := ⟨((1415407639369 : Rat) / 1099511627776), ((1415407639371 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082P02LogValue_exact : logI q11EdgeS001G025082P02LogArgument = q11EdgeS001G025082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P02LogArgument q11EdgeS001G025082P02LogK q11EdgeS001G025082P02LogPositive q11EdgeS001G025082P02LogValue q11EdgeS001G025082P02LogK_exact q11EdgeS001G025082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P02LogArgument = N3.frac (5689615456769756044452167298117746250511241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (5689615456769756044452167298117746250511241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5689615456769756044452167298117746250511240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P02LogPositive.lo = N3.frac (1415407639369) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G025082P02LogPositive.hi = N3.frac (1415407639371) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G025082P02LogValue.lo = N3.frac (1415407639369) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G025082P02LogValue.hi = N3.frac (1415407639371) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1415407639369 : Int) * 1099511627776 = (1415407639369 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G025082P02LogPositive.lo = q11EdgeS001G025082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1415407639371 : Int) * 1099511627776 = (1415407639371 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G025082P02LogPositive.hi = q11EdgeS001G025082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P02AtanMagnitude : Rat := ((2380945289732409328829 : Rat) / 143927009525000000000)
def q11EdgeS001G025082P02AtanReduced : Rat := ((143927009525000000000 : Rat) / 2380945289732409328829)
def q11EdgeS001G025082P02AtanRatio : Rat := ((143927009525000000000 : Rat) / 2380945289732409328829)
def q11EdgeS001G025082P02AtanDown : Rat := ((66464954573 : Rat) / 1099511627776)
def q11EdgeS001G025082P02AtanUp : Rat := ((33232477287 : Rat) / 549755813888)
def q11EdgeS001G025082P02AtanIndex : Nat := 0
theorem q11EdgeS001G025082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P02AtanArgument = q11EdgeS001G025082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P02AtanArgument = N3.frac (2380945289732409328829) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (2380945289732409328829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2380945289732409328829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P02AtanMagnitude = N3.frac (2380945289732409328829) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2380945289732409328829 : Int) * 143927009525000000000 = (2380945289732409328829 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082P02AtanArgument = q11EdgeS001G025082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P02AtanMagnitude = q11EdgeS001G025082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P02AtanMagnitude = N3.frac (2380945289732409328829) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (2380945289732409328829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2237018280207409328828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (2380945289732409328829 : Int) = (143927009525000000000 : Int) * 1 * (2380945289732409328829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P02AtanMagnitude) = N3.frac (143927009525000000000) (2380945289732409328829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P02AtanReduced = N3.frac (143927009525000000000) (2380945289732409328829) := rfl
  have hInt14 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 2380945289732409328829 = (143927009525000000000 : Int) * 2380945289732409328829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P02AtanMagnitude) = q11EdgeS001G025082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P02AtanIndex_exact : atIdx q11EdgeS001G025082P02AtanReduced = q11EdgeS001G025082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P02AtanReduced = N3.frac (143927009525000000000) (2380945289732409328829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2380945289732409328829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2380945289732409328828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 2380945289732409328829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1229529213532409328828 rfl
  have hBridge13 : q11EdgeS001G025082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P02AtanIndex]
theorem q11EdgeS001G025082P02AtanRatio_exact : (q11EdgeS001G025082P02AtanReduced - (q11EdgeS001G025082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P02AtanReduced * ((q11EdgeS001G025082P02AtanIndex : Rat) / 4)) = q11EdgeS001G025082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P02AtanReduced = N3.frac (143927009525000000000) (2380945289732409328829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 2380945289732409328829) * (2380945289732409328829 : Int) = (143927009525000000000 : Int) * 2380945289732409328829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P02AtanReduced - ((q11EdgeS001G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (2380945289732409328829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2380945289732409328829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P02AtanReduced * ((q11EdgeS001G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P02AtanReduced * ((q11EdgeS001G025082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (2380945289732409328829 : Int) = (143927009525000000000 : Int) * 2380945289732409328829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P02AtanReduced - ((q11EdgeS001G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P02AtanReduced * ((q11EdgeS001G025082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (2380945289732409328829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P02AtanRatio = N3.frac (143927009525000000000) (2380945289732409328829) := rfl
  have hInt35 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2380945289732409328829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 2380945289732409328829 = (143927009525000000000 : Int) * 2380945289732409328829 := rfl
  have hBridge38 : ((q11EdgeS001G025082P02AtanReduced - ((q11EdgeS001G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P02AtanReduced * ((q11EdgeS001G025082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P02AtanDown_exact : rdn q11EdgeS001G025082P02AtanRatio = q11EdgeS001G025082P02AtanDown := by
  have hBridge1 : q11EdgeS001G025082P02AtanRatio = N3.frac (143927009525000000000) (2380945289732409328829) := rfl
  have hInt2 : 0 < (2380945289732409328829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66464954573 : Int) * 2380945289732409328829 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901697199939095714983 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((66464954573 : Int)+1) * 2380945289732409328829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1479248089793313613845 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P02AtanRatio) = N3.frac (66464954573) 1099511627776 := root129_rdn_cert (66464954573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66464954573 : Int) * 1099511627776 = (66464954573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P02AtanRatio) = q11EdgeS001G025082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P02AtanUp_exact : rup q11EdgeS001G025082P02AtanRatio = q11EdgeS001G025082P02AtanUp := by
  have hBridge1 : q11EdgeS001G025082P02AtanRatio = N3.frac (143927009525000000000) (2380945289732409328829) := rfl
  have hInt2 : 0 < (2380945289732409328829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66464954574 : Int)-1) * 2380945289732409328829 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901697199939095714982 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (66464954574 : Int) * 2380945289732409328829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1479248089793313613846 rfl
  have hBridge5 : (rup q11EdgeS001G025082P02AtanRatio) = N3.frac (66464954574) 1099511627776 := root129_rup_cert (66464954574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P02AtanUp = N3.frac (33232477287) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66464954574 : Int) * 549755813888 = (33232477287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P02AtanRatio) = q11EdgeS001G025082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P02AtanH0 : Rat := ((8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G025082P02AtanH1 : Rat := ((2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G025082P02AtanH2 : Rat := ((1221238195706677654490878277761702940664377766727371188885243706504398792413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G025082P02AtanH3 : Rat := ((144278670056817922048109411552414711073942907041199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G025082P02AtanH4 : Rat := ((13258425704083402339256975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G025082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P02AtanP1 : Rat := ((4417590186390953612329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G025082P02AtanP2 : Rat := ((19515103054897660278164522733381094020804241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G025082P02AtanP3 : Rat := ((86209727741724023313466569201516890668635674528006227096713087289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G025082P02AtanP4 : Rat := ((380839247243275992588531728192310039671711419357621760068088573827314049272124443586081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G025082P02AtanP5 : Rat := ((1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G025082P02AtanP6 : Rat := ((7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G025082P02AtanH6_exact : hsum (-q11EdgeS001G025082P02AtanDown ^ 2) 6 0 = q11EdgeS001G025082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge8 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (-4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P02AtanH5_exact : hsum (-q11EdgeS001G025082P02AtanDown ^ 2) 5 1 = q11EdgeS001G025082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge8 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (-4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4417590186390953612329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH6)) = q11EdgeS001G025082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P02AtanDown ^ 2) 5 0 q11EdgeS001G025082P02AtanH6 q11EdgeS001G025082P02AtanH5 q11EdgeS001G025082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a4a1c0f82b36741 : q11EdgeS001G025082P02AtanH4 = N3.frac (13258425704083402339256975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanH4_exact : hsum (-q11EdgeS001G025082P02AtanDown ^ 2) 4 2 = q11EdgeS001G025082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge8 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (-4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P02AtanH4 = N3.frac (13258425704083402339256975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a4a1c0f82b36741
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4417590186390953612329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4417590186390953612329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH5) = N3.frac (-4417590186390953612329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4417590186390953612329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258425704083402339256975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH5)) = N3.frac (13258425704083402339256975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258425704083402339256975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258425704083402339256975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH5)) = q11EdgeS001G025082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P02AtanDown ^ 2) 4 1 q11EdgeS001G025082P02AtanH5 q11EdgeS001G025082P02AtanH4 q11EdgeS001G025082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a999433e52d2c31 : q11EdgeS001G025082P02AtanH3 = N3.frac (144278670056817922048109411552414711073942907041199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanH3_exact : hsum (-q11EdgeS001G025082P02AtanDown ^ 2) 3 3 = q11EdgeS001G025082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge8 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (-4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P02AtanH3 = N3.frac (144278670056817922048109411552414711073942907041199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a999433e52d2c31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P02AtanH4 = N3.frac (13258425704083402339256975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a4a1c0f82b36741
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4417590186390953612329 : Int) * (13258425704083402339256975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-58570291277352407722198126642472553142059244775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH4) = N3.frac (-58570291277352407722198126642472553142059244775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-58570291277352407722198126642472553142059244775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144278670056817922048109411552414711073942907041199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH4)) = N3.frac (144278670056817922048109411552414711073942907041199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144278670056817922048109411552414711073942907041199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144278670056817922048109411552414711073942907041199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH4)) = q11EdgeS001G025082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P02AtanDown ^ 2) 3 2 q11EdgeS001G025082P02AtanH4 q11EdgeS001G025082P02AtanH3 q11EdgeS001G025082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_acbd8ef1418cef64 : q11EdgeS001G025082P02AtanH2 = N3.frac (1221238195706677654490878277761702940664377766727371188885243706504398792413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanH2_exact : hsum (-q11EdgeS001G025082P02AtanDown ^ 2) 2 4 = q11EdgeS001G025082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge8 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (-4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P02AtanH2 = N3.frac (1221238195706677654490878277761702940664377766727371188885243706504398792413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_acbd8ef1418cef64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P02AtanH3 = N3.frac (144278670056817922048109411552414711073942907041199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a999433e52d2c31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4417590186390953612329 : Int) * (144278670056817922048109411552414711073942907041199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-637364036948537182069378050627918160813714761486549818605878198277342471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH3) = N3.frac (-637364036948537182069378050627918160813714761486549818605878198277342471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-637364036948537182069378050627918160813714761486549818605878198277342471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221238195706677654490878277761702940664377766727371188885243706504398792413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH3)) = N3.frac (1221238195706677654490878277761702940664377766727371188885243706504398792413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221238195706677654490878277761702940664377766727371188885243706504398792413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221238195706677654490878277761702940664377766727371188885243706504398792413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH3)) = q11EdgeS001G025082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P02AtanDown ^ 2) 2 3 q11EdgeS001G025082P02AtanH3 q11EdgeS001G025082P02AtanH2 q11EdgeS001G025082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0cfb84568a1a27f5 : q11EdgeS001G025082P02AtanH1 = N3.frac (2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanH1_exact : hsum (-q11EdgeS001G025082P02AtanDown ^ 2) 1 5 = q11EdgeS001G025082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge8 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (-4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P02AtanH1 = N3.frac (2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0cfb84568a1a27f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P02AtanH2 = N3.frac (1221238195706677654490878277761702940664377766727371188885243706504398792413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_acbd8ef1418cef64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4417590186390953612329 : Int) * (1221238195706677654490878277761702940664377766727371188885243706504398792413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5394929868599614025270078594291074789397071535398792736711744348884821872895327840040247748459877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH2) = N3.frac (-5394929868599614025270078594291074789397071535398792736711744348884821872895327840040247748459877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5394929868599614025270078594291074789397071535398792736711744348884821872895327840040247748459877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH2)) = N3.frac (2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH2)) = q11EdgeS001G025082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P02AtanDown ^ 2) 1 4 q11EdgeS001G025082P02AtanH2 q11EdgeS001G025082P02AtanH1 q11EdgeS001G025082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_92867c81d2ac24e3 : q11EdgeS001G025082P02AtanH0 = N3.frac (8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanH0_exact : hsum (-q11EdgeS001G025082P02AtanDown ^ 2) 0 6 = q11EdgeS001G025082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge8 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (-4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P02AtanH0 = N3.frac (8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_92867c81d2ac24e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P02AtanH1 = N3.frac (2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0cfb84568a1a27f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4417590186390953612329 : Int) * (2461670096620051531140979992031541617576726651786535156552121312685778961403744507436480962663285403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10874649660960810231418554194734590015107357589635158238363979949258941801624789137570826102846447054678905762805946533587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH1) = N3.frac (-10874649660960810231418554194734590015107357589635158238363979949258941801624789137570826102846447054678905762805946533587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10874649660960810231418554194734590015107357589635158238363979949258941801624789137570826102846447054678905762805946533587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH1)) = N3.frac (8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P02AtanDown ^ 2)) * q11EdgeS001G025082P02AtanH1)) = q11EdgeS001G025082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P02AtanDown ^ 2) 0 5 q11EdgeS001G025082P02AtanH1 q11EdgeS001G025082P02AtanH0 q11EdgeS001G025082P02AtanH1_exact hBridge33
theorem q11EdgeS001G025082P02AtanP0_exact : (q11EdgeS001G025082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_924718db3755b739 : q11EdgeS001G025082P02AtanP1 = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanP1_exact : (q11EdgeS001G025082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P02AtanP1 = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_924718db3755b739
  have hBridge2 : q11EdgeS001G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge10 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4417590186390953612329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P02AtanP0 * (q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4417590186390953612329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4417590186390953612329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P02AtanP0 * (q11EdgeS001G025082P02AtanDown ^ 2)) = q11EdgeS001G025082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02AtanDown ^ 2) 0 q11EdgeS001G025082P02AtanP0 q11EdgeS001G025082P02AtanP1 q11EdgeS001G025082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e41b8416f10bf3c7 : q11EdgeS001G025082P02AtanP2 = N3.frac (19515103054897660278164522733381094020804241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanP2_exact : (q11EdgeS001G025082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P02AtanP2 = N3.frac (19515103054897660278164522733381094020804241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e41b8416f10bf3c7
  have hBridge2 : q11EdgeS001G025082P02AtanP1 = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_924718db3755b739
  have hBridge3 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge10 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4417590186390953612329 : Int) * (4417590186390953612329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19515103054897660278164522733381094020804241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P02AtanP1 * (q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (19515103054897660278164522733381094020804241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19515103054897660278164522733381094020804241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19515103054897660278164522733381094020804241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P02AtanP1 * (q11EdgeS001G025082P02AtanDown ^ 2)) = q11EdgeS001G025082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02AtanDown ^ 2) 1 q11EdgeS001G025082P02AtanP1 q11EdgeS001G025082P02AtanP2 q11EdgeS001G025082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc8c2beaf214ea73 : q11EdgeS001G025082P02AtanP3 = N3.frac (86209727741724023313466569201516890668635674528006227096713087289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanP3_exact : (q11EdgeS001G025082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P02AtanP3 = N3.frac (86209727741724023313466569201516890668635674528006227096713087289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc8c2beaf214ea73
  have hBridge2 : q11EdgeS001G025082P02AtanP2 = N3.frac (19515103054897660278164522733381094020804241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e41b8416f10bf3c7
  have hBridge3 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge10 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19515103054897660278164522733381094020804241 : Int) * (4417590186390953612329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (86209727741724023313466569201516890668635674528006227096713087289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P02AtanP2 * (q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (86209727741724023313466569201516890668635674528006227096713087289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86209727741724023313466569201516890668635674528006227096713087289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (86209727741724023313466569201516890668635674528006227096713087289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P02AtanP2 * (q11EdgeS001G025082P02AtanDown ^ 2)) = q11EdgeS001G025082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02AtanDown ^ 2) 2 q11EdgeS001G025082P02AtanP2 q11EdgeS001G025082P02AtanP3 q11EdgeS001G025082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6bfc827d64b5e4af : q11EdgeS001G025082P02AtanP4 = N3.frac (380839247243275992588531728192310039671711419357621760068088573827314049272124443586081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanP4_exact : (q11EdgeS001G025082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P02AtanP4 = N3.frac (380839247243275992588531728192310039671711419357621760068088573827314049272124443586081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bfc827d64b5e4af
  have hBridge2 : q11EdgeS001G025082P02AtanP3 = N3.frac (86209727741724023313466569201516890668635674528006227096713087289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc8c2beaf214ea73
  have hBridge3 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge10 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86209727741724023313466569201516890668635674528006227096713087289 : Int) * (4417590186390953612329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (380839247243275992588531728192310039671711419357621760068088573827314049272124443586081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P02AtanP3 * (q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (380839247243275992588531728192310039671711419357621760068088573827314049272124443586081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (380839247243275992588531728192310039671711419357621760068088573827314049272124443586081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (380839247243275992588531728192310039671711419357621760068088573827314049272124443586081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P02AtanP3 * (q11EdgeS001G025082P02AtanDown ^ 2)) = q11EdgeS001G025082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02AtanDown ^ 2) 3 q11EdgeS001G025082P02AtanP3 q11EdgeS001G025082P02AtanP4 q11EdgeS001G025082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c18708f94e8301f : q11EdgeS001G025082P02AtanP5 = N3.frac (1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanP5_exact : (q11EdgeS001G025082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P02AtanP5 = N3.frac (1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c18708f94e8301f
  have hBridge2 : q11EdgeS001G025082P02AtanP4 = N3.frac (380839247243275992588531728192310039671711419357621760068088573827314049272124443586081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bfc827d64b5e4af
  have hBridge3 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge10 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (380839247243275992588531728192310039671711419357621760068088573827314049272124443586081 : Int) * (4417590186390953612329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P02AtanP4 * (q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P02AtanP4 * (q11EdgeS001G025082P02AtanDown ^ 2)) = q11EdgeS001G025082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02AtanDown ^ 2) 4 q11EdgeS001G025082P02AtanP4 q11EdgeS001G025082P02AtanP5 q11EdgeS001G025082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da917124e86c3a28 : q11EdgeS001G025082P02AtanP6 = N3.frac (7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanP6_exact : (q11EdgeS001G025082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P02AtanP6 = N3.frac (7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da917124e86c3a28
  have hBridge2 : q11EdgeS001G025082P02AtanP5 = N3.frac (1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c18708f94e8301f
  have hBridge3 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66464954573 : Int) * (66464954573 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4417590186390953612329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P02AtanDown ^ 2) = (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanDown) := pow_two q11EdgeS001G025082P02AtanDown
  have hBridge10 : (q11EdgeS001G025082P02AtanDown ^ 2) = N3.frac (4417590186390953612329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1682391721214414058774922402970377862398035807187149188248336779315353155740575617967051416145063541814392649 : Int) * (4417590186390953612329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P02AtanP5 * (q11EdgeS001G025082P02AtanDown ^ 2)) = N3.frac (7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P02AtanP5 * (q11EdgeS001G025082P02AtanDown ^ 2)) = q11EdgeS001G025082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P02AtanDown ^ 2) 5 q11EdgeS001G025082P02AtanP5 q11EdgeS001G025082P02AtanP6 q11EdgeS001G025082P02AtanP5_exact hBridge19
def q11EdgeS001G025082P02AtanSeries : QI := ⟨((9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Rat) / (45045 * 2 ^ 520)), ((9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G025082P02AtanShifted : QI := ⟨((9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Rat) / (45045 * 2 ^ 520)), ((9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G025082P02AtanPositive : QI := ⟨((4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G025082P02AtanValue : QI := ⟨((830362326047 : Rat) / 549755813888), ((25948822689 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_4ea88f856cd7527f : q11EdgeS001G025082P02AtanSeries.lo = N3.frac (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0529e5252fc18ea : q11EdgeS001G025082P02AtanSeries.hi = N3.frac (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanSeries_exact : atser q11EdgeS001G025082P02AtanRatio = q11EdgeS001G025082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P02AtanRatio q11EdgeS001G025082P02AtanDown q11EdgeS001G025082P02AtanUp q11EdgeS001G025082P02AtanH0 q11EdgeS001G025082P02AtanP6 q11EdgeS001G025082P02AtanSeries
    q11EdgeS001G025082P02AtanDown_exact q11EdgeS001G025082P02AtanUp_exact q11EdgeS001G025082P02AtanH0_exact q11EdgeS001G025082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P02AtanDown = N3.frac (66464954573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P02AtanUp = N3.frac (33232477287) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G025082P02AtanH0 = N3.frac (8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_92867c81d2ac24e3
  have hBridge7 : q11EdgeS001G025082P02AtanP6 = N3.frac (7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da917124e86c3a28
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (66464954573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66464954573 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (66464954573 : Int) * (8936621177910177452926341376795701554537323214563624313719870690464085068486729950254150323012831138870725585122764118014253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (593972120625909695483118125523816580123988669488989622029629506089129558364978099996960651023761098141162630534733361732011736611528969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanH0) = N3.frac (593972120625909695483118125523816580123988669488989622029629506089129558364978099996960651023761098141162630534733361732011736611528969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66464954573 : Int) * (7432117157302180668545703469294656927439159632393143916577824402819479199723183415609259368361834881108449223326518458969733369521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (493975329241303333368728951060997873033863502188305689691996400552567538129119779893416403036344028799799933514874181321669292787135487769533 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanP6) = N3.frac (493975329241303333368728951060997873033863502188305689691996400552567538129119779893416403036344028799799933514874181321669292787135487769533) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (493975329241303333368728951060997873033863502188305689691996400552567538129119779893416403036344028799799933514874181321669292787135487769533 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (493975329241303333368728951060997873033863502188305689691996400552567538129119779893416403036344028799799933514874181321669292787135487769533 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanP6) / (13 : Rat)) = N3.frac (493975329241303333368728951060997873033863502188305689691996400552567538129119779893416403036344028799799933514874181321669292787135487769533) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((593972120625909695483118125523816580123988669488989622029629506089129558364978099996960651023761098141162630534733361732011736611528969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (493975329241303333368728951060997873033863502188305689691996400552567538129119779893416403036344028799799933514874181321669292787135487769533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanH0) - ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanP6) / (13 : Rat))) = N3.frac (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((593972120625909695483118125523816580123988669488989622029629506089129558364978099996960651023761098141162630534733361732011736611528969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (493975329241303333368728951060997873033863502188305689691996400552567538129119779893416403036344028799799933514874181321669292787135487769533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9334887025826926163524256408610708827548088691797934956554937600299080069572699890648113457328979121591186757115706099127343823405313390883348930114486055194917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanH0) + ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanP6) / (13 : Rat))) = N3.frac (9334887025826926163524256408610708827548088691797934956554937600299080069572699890648113457328979121591186757115706099127343823405313390883348930114486055194917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33232477287 : Int) * 1099511627776 - (66464954573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G025082P02AtanUp - q11EdgeS001G025082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9334887025826926163524256408610708827548088691797934956554937600299080069572699890648113457328979121591186757115706099127343823405313390883348930114486055194917 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanH0) + ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P02AtanUp - q11EdgeS001G025082P02AtanDown)) = N3.frac (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P02AtanSeries.lo = N3.frac (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea88f856cd7527f
  have hBridge52 : q11EdgeS001G025082P02AtanSeries.hi = N3.frac (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0529e5252fc18ea
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanH0) - ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanP6) / (13 : Rat))) = q11EdgeS001G025082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanH0) + ((q11EdgeS001G025082P02AtanDown * q11EdgeS001G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P02AtanUp - q11EdgeS001G025082P02AtanDown)) = q11EdgeS001G025082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b3079ded9f2ad68e : q11EdgeS001G025082P02AtanShifted.lo = N3.frac (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a45efb41b531299e : q11EdgeS001G025082P02AtanShifted.hi = N3.frac (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanShifted_exact : atanS q11EdgeS001G025082P02AtanReduced = q11EdgeS001G025082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P02AtanReduced q11EdgeS001G025082P02AtanRatio q11EdgeS001G025082P02AtanIndex q11EdgeS001G025082P02AtanSeries q11EdgeS001G025082P02AtanShifted
    q11EdgeS001G025082P02AtanIndex_exact q11EdgeS001G025082P02AtanRatio_exact q11EdgeS001G025082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P02AtanSeries.lo = N3.frac (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea88f856cd7527f
  have hBridge5 : q11EdgeS001G025082P02AtanSeries.hi = N3.frac (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0529e5252fc18ea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P02AtanSeries.lo) = N3.frac (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P02AtanSeries.hi) = N3.frac (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P02AtanShifted.lo = N3.frac (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3079ded9f2ad68e
  have hBridge17 : q11EdgeS001G025082P02AtanShifted.hi = N3.frac (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a45efb41b531299e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P02AtanSeries.lo) = q11EdgeS001G025082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P02AtanSeries.hi) = q11EdgeS001G025082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a313a9e71fed8df4 : q11EdgeS001G025082P02AtanPositive.lo = N3.frac (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98e71402a3376f55 : q11EdgeS001G025082P02AtanPositive.hi = N3.frac (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P02AtanPositive_exact : atanP q11EdgeS001G025082P02AtanMagnitude = q11EdgeS001G025082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P02AtanMagnitude q11EdgeS001G025082P02AtanReduced q11EdgeS001G025082P02AtanShifted q11EdgeS001G025082P02AtanPositive
    q11EdgeS001G025082P02AtanReduced_exact q11EdgeS001G025082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P02AtanMagnitude = N3.frac (2380945289732409328829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (2380945289732409328829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2237018280207409328828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P02AtanShifted.lo = N3.frac (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3079ded9f2ad68e
  have hBridge24 : q11EdgeS001G025082P02AtanShifted.hi = N3.frac (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a45efb41b531299e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9334887025967545326973240278673292874764121868040380559891281225789530794819024760623249799687298310003681752956600503239707584733638844947822470926107896172837 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P02AtanShifted.hi) = N3.frac (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9334887025826922740275224766378608582256457839082674831880867435340650504037644061355074222528904460215513715251586516513804565327236831715149915265555812331227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P02AtanShifted.lo) = N3.frac (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P02AtanPositive.lo = N3.frac (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a313a9e71fed8df4
  have hBridge46 : q11EdgeS001G025082P02AtanPositive.hi = N3.frac (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98e71402a3376f55
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P02AtanShifted.hi) = q11EdgeS001G025082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P02AtanShifted.lo) = q11EdgeS001G025082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P02AtanValue_exact : atanI q11EdgeS001G025082P02AtanArgument = q11EdgeS001G025082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P02AtanArgument q11EdgeS001G025082P02AtanMagnitude q11EdgeS001G025082P02AtanPositive q11EdgeS001G025082P02AtanValue
    q11EdgeS001G025082P02AtanMagnitude_exact q11EdgeS001G025082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P02AtanArgument = N3.frac (2380945289732409328829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (2380945289732409328829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2380945289732409328829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P02AtanPositive.lo = N3.frac (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a313a9e71fed8df4
  have hBridge10 : q11EdgeS001G025082P02AtanPositive.hi = N3.frac (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98e71402a3376f55
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660724652094 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1915459657164839634524895182239548225728325722207952672931795210845056600609263494545210958642799333278160394319434974243109200497008489285839586898402228160112748749737951232 rfl
  have hInt13 : (4454225755627715968350603394330074074725499106502045777583048080138037324063200997166327783631635141081261723366139365387025785704906493602527045767524214563925770414935061807 : Int) * 1099511627776 < ((1660724652094 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1033537941488794576169987415632435850503647097072244395913701982672750336571707811949127067533607721899073419411083893729094625925179661315904083606866610239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P02AtanPositive.lo) = N3.frac (1660724652094) 1099511627776 := root129_rdn_cert (1660724652094 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660724652096 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1915531464112657450244092603473947052360661958635549154273586792096673407208839573647446410657649060636362596316380789371609220290070800728056412078445422265878453218101428223 rfl
  have hInt17 : (4454225755630398131350158553685164074478231637719511352261281571524188986340361922374719117381382653745252121491578094440490366246001753294878920224581598566476915830449687249 : Int) * 1099511627776 ≤ (1660724652096 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1033466134540976760450789994398037023871310860644647914571910401421133529972131732846891615518757994540871217414138078600594606132117349873687258426823416134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G025082P02AtanPositive.hi) = N3.frac (1660724652096) 1099511627776 := root129_rup_cert (1660724652096 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P02AtanValue.lo = N3.frac (830362326047) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G025082P02AtanValue.hi = N3.frac (25948822689) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660724652094 : Int) * 549755813888 = (830362326047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P02AtanPositive.lo) = q11EdgeS001G025082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660724652096 : Int) * 17179869184 = (25948822689 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P02AtanPositive.hi) = q11EdgeS001G025082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P02 : EV := ⟨⟨((-276840050627 : Rat) / 549755813888), ((-553680101251 : Rat) / 1099511627776)⟩, ⟨((1415407639369 : Rat) / 2199023255552), ((1415407639371 : Rat) / 2199023255552)⟩, ⟨((830362326047 : Rat) / 549755813888), ((25948822689 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS001G025082P02AtU_exact : edge q11EdgeS001G025082P02U q11EdgeS001G025082Y = q11EdgeS001G025082P02 := by
  refine q11Edge082_exact q11EdgeS001G025082P02U q11EdgeS001G025082Y q11EdgeS001G025082P02LogArgument q11EdgeS001G025082P02AtanArgument q11EdgeS001G025082P02LogValue q11EdgeS001G025082P02AtanValue q11EdgeS001G025082P02
    q11EdgeS001G025082P02LogArgument_exact q11EdgeS001G025082P02AtanArgument_exact q11EdgeS001G025082P02LogValue_exact q11EdgeS001G025082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P02U = N3.frac (2380945289732409328829) (1253160120374639605000) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (1253160120374639605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253160120374639604999 rfl
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (2380945289732409328829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2380945289732409328829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P02LogValue.lo = N3.frac (1415407639369) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G025082P02LogValue.hi = N3.frac (1415407639371) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1415407639369 : Int) * (2199023255552 : Int) = (1415407639369 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.lo) = N3.frac (1415407639369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1415407639371 : Int) * (2199023255552 : Int) = (1415407639371 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.hi) = N3.frac (1415407639371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P02AtanValue.lo = N3.frac (830362326047) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G025082P02AtanValue.hi = N3.frac (25948822689) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1415407639369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783615616183 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.lo) - (1 : Rat)) = N3.frac (-783615616183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2380945289732409328829 : Int) * (-783615616183 : Int) * (2755728247634176190085815336960000 : Int) = (-1865745910311673399395514300839707 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1865745910311673399395514300839707) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (830362326047 : Int) * (2152912693464200148504543232 : Int) = (373473645031774139367734375 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P02AtanValue.lo) = N3.frac (373473645031774139367734375) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1865745910311673399395514300839707 : Int) * 2152912693464200148504543232 + (373473645031774139367734375 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (-1387699644671002501004814300839707 : Int) * 2755728247634176190085815336960000 * 2152912693464200148504543232 := rfl
  have hBridge57 : ((q11EdgeS001G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P02AtanValue.lo)) = N3.frac (-1387699644671002501004814300839707) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1415407639371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783615616181 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.hi) - (1 : Rat)) = N3.frac (-783615616181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2380945289732409328829 : Int) * (-783615616181 : Int) * (2755728247634176190085815336960000 : Int) = (-1865745910306911508816049482182049 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1865745910306911508816049482182049) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67278521670756254640766976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (25948822689 : Int) * (67278521670756254640766976 : Int) = (11671051407256997227265625 : Int) * 250632024074927921 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P02AtanValue.hi) = N3.frac (11671051407256997227265625) (67278521670756254640766976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67278521670756254640766976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1865745910306911508816049482182049 : Int) * 67278521670756254640766976 + (11671051407256997227265625 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (-1387699644665664902387249482182049 : Int) * 2755728247634176190085815336960000 * 67278521670756254640766976 := rfl
  have hBridge77 : ((q11EdgeS001G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P02AtanValue.hi)) = N3.frac (-1387699644665664902387249482182049) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-553680101254 : Int) * 2755728247634176190085815336960000 ≤ (-1387699644671002501004814300839707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2207895012019739188289321322938368 rfl
  have hInt80 : (-1387699644671002501004814300839707 : Int) * 1099511627776 < ((-553680101254 : Int)+1) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547833235614437001796494014021631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P02AtanValue.lo))) = N3.frac (-553680101254) 1099511627776 := root129_rdn_cert (-553680101254 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-553680101251 : Int)-1) * 2755728247634176190085815336960000 < (-1387699644665664902387249482182049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2565190261165007875589493516926975 rfl
  have hInt84 : (-1387699644665664902387249482182049 : Int) * 1099511627776 ≤ (-553680101251 : Int) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190537986469168314496321820033024 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P02AtanValue.hi))) = N3.frac (-553680101251) 1099511627776 := root129_rup_cert (-553680101251 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P02.g.lo = N3.frac (-276840050627) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-553680101254 : Int) * 549755813888 = (-276840050627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P02AtanValue.lo))) = q11EdgeS001G025082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P02.g.hi = N3.frac (-553680101251) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-553680101251 : Int) * 1099511627776 = (-553680101251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P02AtanValue.hi))) = q11EdgeS001G025082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P02.l.lo = N3.frac (1415407639369) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1415407639369 : Int) * 2199023255552 = (1415407639369 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.lo) = q11EdgeS001G025082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P02.l.hi = N3.frac (1415407639371) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1415407639371 : Int) * 2199023255552 = (1415407639371 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P02LogValue.hi) = q11EdgeS001G025082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P02.a.lo = N3.frac (830362326047) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830362326047 : Int) * 549755813888 = (830362326047 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G025082P02AtanValue.lo = q11EdgeS001G025082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P02.a.hi = N3.frac (25948822689) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (25948822689 : Int) * 17179869184 = (25948822689 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS001G025082P02AtanValue.hi = q11EdgeS001G025082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P02_exact : edge (q11EdgeS001G025082X - pinnedEdge 2) q11EdgeS001G025082Y = q11EdgeS001G025082P02 := by
  rw [q11EdgeS001G025082P02U_exact]
  exact q11EdgeS001G025082P02AtU_exact

end Li2Lean.P0.Q11Data
end
