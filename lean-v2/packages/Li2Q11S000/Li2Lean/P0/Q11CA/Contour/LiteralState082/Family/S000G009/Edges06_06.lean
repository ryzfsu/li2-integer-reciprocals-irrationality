/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G009.Coordinates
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
def q11EdgeS000G009082P06U : Rat := ((1757923664624804417889 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082P06LogArgument : Rat := ((3090730654923965950298641611205612143216321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082P06AtanArgument : Rat := ((585974554874934805963 : Rat) / 6952571675000000000)
theorem q11EdgeS000G009082P06U_exact : q11EdgeS000G009082X - pinnedEdge 6 = q11EdgeS000G009082P06U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (32 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (1757923664624804417889 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 6) = N3.frac (1757923664624804417889) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P06U = N3.frac (1757923664624804417889) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1757923664624804417889 : Int) * 1250066367045031805000 = (1757923664624804417889 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 6) = q11EdgeS000G009082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P06LogArgument_exact : q11EdgeS000G009082P06U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P06LogArgument := by
  have hBridge1 : q11EdgeS000G009082P06U = N3.frac (1757923664624804417889) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1757923664624804417889 : Int) * (1757923664624804417889 : Int) * (1562665922017164178753632733461558025000000 : Int) = (3090295610647901839548016611205612143216321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082P06U * q11EdgeS000G009082P06U) = N3.frac (3090295610647901839548016611205612143216321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06U ^ 2) = (q11EdgeS000G009082P06U * q11EdgeS000G009082P06U) := pow_two q11EdgeS000G009082P06U
  have hBridge8 : (q11EdgeS000G009082P06U ^ 2) = N3.frac (3090295610647901839548016611205612143216321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt10 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171543005000000 : Int) * (4171543005000000 : Int) * (62506636880686567150145309338462321 : Int) = (17401771042564430025000000000000 : Int) * 250013273409006361 * 250013273409006361 := rfl
  have hBridge14 : (q11EdgeS000G009082Y * q11EdgeS000G009082Y) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G009082Y ^ 2) = (q11EdgeS000G009082Y * q11EdgeS000G009082Y) := pow_two q11EdgeS000G009082Y
  have hBridge16 : (q11EdgeS000G009082Y ^ 2) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := hBridge15.trans hBridge14
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3090295610647901839548016611205612143216321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (3090730654923965950298641611205612143216321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P06U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (3090730654923965950298641611205612143216321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P06LogArgument = N3.frac (3090730654923965950298641611205612143216321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3090730654923965950298641611205612143216321 : Int) * 1562665922017164178753632733461558025000000 = (3090730654923965950298641611205612143216321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082P06U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P06AtanArgument_exact : q11EdgeS000G009082P06U / q11EdgeS000G009082Y = q11EdgeS000G009082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P06U = N3.frac (1757923664624804417889) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1757923664624804417889 : Int) * 250013273409006361 * (6952571675000000000 : Int) = (585974554874934805963 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P06U / q11EdgeS000G009082Y) = N3.frac (585974554874934805963) (6952571675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P06AtanArgument = N3.frac (585974554874934805963) (6952571675000000000) := rfl
  have hInt10 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (585974554874934805963 : Int) * 6952571675000000000 = (585974554874934805963 : Int) * 6952571675000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P06U / q11EdgeS000G009082Y) = q11EdgeS000G009082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P06LogK : Int := 1
def q11EdgeS000G009082P06LogDown : Rat := ((1087338709295 : Rat) / 1099511627776)
def q11EdgeS000G009082P06LogUp : Rat := ((67958669331 : Rat) / 68719476736)
def q11EdgeS000G009082P06LogY : Rat := ((-12172918481 : Rat) / 2186850337071)
theorem q11EdgeS000G009082P06LogK_exact : logRed q11EdgeS000G009082P06LogArgument = q11EdgeS000G009082P06LogK := by
  have hBridge1 : q11EdgeS000G009082P06LogArgument = N3.frac (3090730654923965950298641611205612143216321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (456296405084808938872844753237166961718081 : Int) * 3090730654923965950298641611205612143216321 + (-902489308211670536986449649695241008722216 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P06LogArgument.num = (3090730654923965950298641611205612143216321 : Int) ∧ q11EdgeS000G009082P06LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (456296405084808938872844753237166961718081) (-902489308211670536986449649695241008722216) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3090730654923965950298641611205612143216321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3090730654923965950298641611205612143216321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3090730654923965950298641611205612143216321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125331844034328357507265466923116050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3090730654923965950298641611205612143216321 : Int) * 1 * (3125331844034328357507265466923116050000000 : Int) = (3090730654923965950298641611205612143216321 : Int) * 1562665922017164178753632733461558025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P06LogArgument / pow2z (1 : Int)) = N3.frac (3090730654923965950298641611205612143216321) (3125331844034328357507265466923116050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3125331844034328357507265466923116050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125331844034328357507265466923116049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3090730654923965950298641611205612143216321 : Int) * 3 ≤ (4 : Int) * 3125331844034328357507265466923116050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3229135411365415579133137034075627770351037 rfl
  have hBridge42 : (q11EdgeS000G009082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3125331844034328357507265466923116050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125331844034328357507265466923116049999999 rfl
  have hInt45 : (2 : Int) * 3125331844034328357507265466923116050000000 ≤ (3090730654923965950298641611205612143216321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3021528276703241135881393899770604329648963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3090730654923965950298641611205612143216321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G009082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G009082P06LogDown_exact : rdn (q11EdgeS000G009082P06LogArgument / pow2z q11EdgeS000G009082P06LogK) = q11EdgeS000G009082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogArgument = N3.frac (3090730654923965950298641611205612143216321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125331844034328357507265466923116050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090730654923965950298641611205612143216321 : Int) * 1 * (3125331844034328357507265466923116050000000 : Int) = (3090730654923965950298641611205612143216321 : Int) * 1562665922017164178753632733461558025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P06LogArgument / pow2z q11EdgeS000G009082P06LogK) = N3.frac (3090730654923965950298641611205612143216321) (3125331844034328357507265466923116050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125331844034328357507265466923116050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087338709295 : Int) * 3125331844034328357507265466923116050000000 ≤ (3090730654923965950298641611205612143216321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1783509602290794869223408607790454050132096 rfl
  have hInt18 : (3090730654923965950298641611205612143216321 : Int) * 1099511627776 < ((1087338709295 : Int)+1) * 3125331844034328357507265466923116050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341822241743533488283856859132661999867903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P06LogArgument / pow2z q11EdgeS000G009082P06LogK)) = N3.frac (1087338709295) 1099511627776 := root129_rdn_cert (1087338709295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P06LogDown = N3.frac (1087338709295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087338709295 : Int) * 1099511627776 = (1087338709295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P06LogArgument / pow2z q11EdgeS000G009082P06LogK)) = q11EdgeS000G009082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P06LogUp_exact : rup (q11EdgeS000G009082P06LogArgument / pow2z q11EdgeS000G009082P06LogK) = q11EdgeS000G009082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogArgument = N3.frac (3090730654923965950298641611205612143216321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125331844034328357507265466923116050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090730654923965950298641611205612143216321 : Int) * 1 * (3125331844034328357507265466923116050000000 : Int) = (3090730654923965950298641611205612143216321 : Int) * 1562665922017164178753632733461558025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P06LogArgument / pow2z q11EdgeS000G009082P06LogK) = N3.frac (3090730654923965950298641611205612143216321) (3125331844034328357507265466923116050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125331844034328357507265466923116050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087338709296 : Int)-1) * 3125331844034328357507265466923116050000000 < (3090730654923965950298641611205612143216321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1783509602290794869223408607790454050132095 rfl
  have hInt18 : (3090730654923965950298641611205612143216321 : Int) * 1099511627776 ≤ (1087338709296 : Int) * 3125331844034328357507265466923116050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1341822241743533488283856859132661999867904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P06LogArgument / pow2z q11EdgeS000G009082P06LogK)) = N3.frac (1087338709296) 1099511627776 := root129_rup_cert (1087338709296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P06LogUp = N3.frac (67958669331) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087338709296 : Int) * 68719476736 = (67958669331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P06LogArgument / pow2z q11EdgeS000G009082P06LogK)) = q11EdgeS000G009082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P06LogY_exact : logCoordinate q11EdgeS000G009082P06LogDown = q11EdgeS000G009082P06LogY := by
  have hBridge1 : q11EdgeS000G009082P06LogDown = N3.frac (1087338709295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087338709295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12172918481 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P06LogDown - (1 : Rat)) = N3.frac (-12172918481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087338709295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186850337071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P06LogDown + (1 : Rat)) = N3.frac (2186850337071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12172918481 : Int) * 1099511627776 * (2186850337071 : Int) = (-12172918481 : Int) * 1099511627776 * (2186850337071 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P06LogDown - (1 : Rat)) / (q11EdgeS000G009082P06LogDown + (1 : Rat))) = N3.frac (-12172918481) (2186850337071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P06LogDown = ((q11EdgeS000G009082P06LogDown - (1 : Rat)) / (q11EdgeS000G009082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P06LogDown = N3.frac (-12172918481) (2186850337071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt23 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12172918481 : Int) * 2186850337071 = (-12172918481 : Int) * 2186850337071 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P06LogDown = q11EdgeS000G009082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P06LogH0 : Rat := ((321021840201610399094597670493139965792536737273698781646276109006802687881914789633366472469714620638759819578110679648165764 : Rat) / 321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795)
def q11EdgeS000G009082P06LogH1 : Rat := ((22375811243069914185513536052937856054812372397302757656070765228838678368827523930658811571453181529 : Rat) / 67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995)
def q11EdgeS000G009082P06LogH2 : Rat := ((2807329919017975831875490255815784982396641651938303819186313970140559624224 : Rat) / 14036338933485596389613461493223966937254081173535206520697766069246319093195)
def q11EdgeS000G009082P06LogH3 : Rat := ((83860634623892747451546049662820055765422005171197 : Rat) / 587010295393030427948320677282255069644879161618479)
def q11EdgeS000G009082P06LogH4 : Rat := ((1948399703100819078799100 : Rat) / 17535152788074336495149817)
def q11EdgeS000G009082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P06LogP1 : Rat := ((148179944345071347361 : Rat) / 4782314396747546316859041)
def q11EdgeS000G009082P06LogP2 : Rat := ((21957295906108441974989290337535921664321 : Rat) / 22870530989338847842142364049957989726423863439681)
def q11EdgeS000G009082P06LogP3 : Rat := ((3253630885335411872506171865301856250526211539468197031206881 : Rat) / 109374069611576075763221777869277664446135697456118492369073501838283005921)
def q11EdgeS000G009082P06LogP4 : Rat := ((482122843508406545902953557906385279646966137793970607036398657962642590604391041 : Rat) / 523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761)
def q11EdgeS000G009082P06LogP5 : Rat := ((71440936118563224704095486770053206556676884821162223672807380690660685240074860553422439840787392801 : Rat) / 2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201)
def q11EdgeS000G009082P06LogP6 : Rat := ((10586113938008496080276027392346455179130223591065200374714730042259274534227456797678104027624916216830655100983421748161 : Rat) / 11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241)
theorem q11EdgeS000G009082P06LogH6_exact : hsum (q11EdgeS000G009082P06LogY ^ 2) 6 0 = q11EdgeS000G009082P06LogH6 := by
  have hBridge1 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt2 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge6 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge8 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P06LogH5_exact : hsum (q11EdgeS000G009082P06LogY ^ 2) 5 1 = q11EdgeS000G009082P06LogH5 := by
  have hBridge1 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt2 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge6 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge8 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148179944345071347361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782314396747546316859041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH6)) = q11EdgeS000G009082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 5 0 q11EdgeS000G009082P06LogH6 q11EdgeS000G009082P06LogH5 q11EdgeS000G009082P06LogH6_exact hBridge32
theorem q11EdgeS000G009082P06LogH4_exact : hsum (q11EdgeS000G009082P06LogY ^ 2) 4 2 = q11EdgeS000G009082P06LogH4 := by
  have hBridge1 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt2 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge6 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge8 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogH4 = N3.frac (1948399703100819078799100) (17535152788074336495149817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52605458364223009485449451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148179944345071347361 : Int) * (1 : Int) * (52605458364223009485449451 : Int) = (148179944345071347361 : Int) * 4782314396747546316859041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH5) = N3.frac (148179944345071347361) (52605458364223009485449451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52605458364223009485449451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17535152788074336495149817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52605458364223009485449451 + (148179944345071347361 : Int) * 9) * (17535152788074336495149817 : Int) = (1948399703100819078799100 : Int) * 9 * 52605458364223009485449451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH5)) = N3.frac (1948399703100819078799100) (17535152788074336495149817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17535152788074336495149817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17535152788074336495149817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1948399703100819078799100 : Int) * 17535152788074336495149817 = (1948399703100819078799100 : Int) * 17535152788074336495149817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH5)) = q11EdgeS000G009082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 4 1 q11EdgeS000G009082P06LogH5 q11EdgeS000G009082P06LogH4 q11EdgeS000G009082P06LogH5_exact hBridge32
theorem q11EdgeS000G009082P06LogH3_exact : hsum (q11EdgeS000G009082P06LogY ^ 2) 3 3 = q11EdgeS000G009082P06LogH3 := by
  have hBridge1 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt2 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge6 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge8 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogH3 = N3.frac (83860634623892747451546049662820055765422005171197) (587010295393030427948320677282255069644879161618479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P06LogH4 = N3.frac (1948399703100819078799100) (17535152788074336495149817) := rfl
  have hInt19 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17535152788074336495149817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83858613627575775421188668183179295663554165945497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148179944345071347361 : Int) * (1948399703100819078799100 : Int) * (83858613627575775421188668183179295663554165945497 : Int) = (288713759567432908197354234394300266834175100 : Int) * 4782314396747546316859041 * 17535152788074336495149817 := rfl
  have hBridge23 : ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH4) = N3.frac (288713759567432908197354234394300266834175100) (83858613627575775421188668183179295663554165945497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83858613627575775421188668183179295663554165945497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587010295393030427948320677282255069644879161618479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83858613627575775421188668183179295663554165945497 + (288713759567432908197354234394300266834175100 : Int) * 7) * (587010295393030427948320677282255069644879161618479 : Int) = (83860634623892747451546049662820055765422005171197 : Int) * 7 * 83858613627575775421188668183179295663554165945497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH4)) = N3.frac (83860634623892747451546049662820055765422005171197) (587010295393030427948320677282255069644879161618479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587010295393030427948320677282255069644879161618479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587010295393030427948320677282255069644879161618479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83860634623892747451546049662820055765422005171197 : Int) * 587010295393030427948320677282255069644879161618479 = (83860634623892747451546049662820055765422005171197 : Int) * 587010295393030427948320677282255069644879161618479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH4)) = q11EdgeS000G009082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 3 2 q11EdgeS000G009082P06LogH4 q11EdgeS000G009082P06LogH3 q11EdgeS000G009082P06LogH4_exact hBridge32
theorem q11EdgeS000G009082P06LogH2_exact : hsum (q11EdgeS000G009082P06LogY ^ 2) 2 4 = q11EdgeS000G009082P06LogH2 := by
  have hBridge1 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt2 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge6 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge8 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogH2 = N3.frac (2807329919017975831875490255815784982396641651938303819186313970140559624224) (14036338933485596389613461493223966937254081173535206520697766069246319093195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P06LogH3 = N3.frac (83860634623892747451546049662820055765422005171197) (587010295393030427948320677282255069644879161618479) := rfl
  have hInt19 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587010295393030427948320677282255069644879161618479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2807267786697119277922692298644793387450816234707041304139553213849263818639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148179944345071347361 : Int) * (83860634623892747451546049662820055765422005171197 : Int) * (2807267786697119277922692298644793387450816234707041304139553213849263818639 : Int) = (12426464171310790559591434198318989165083446252503009352151258259161117 : Int) * 4782314396747546316859041 * 587010295393030427948320677282255069644879161618479 := rfl
  have hBridge23 : ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH3) = N3.frac (12426464171310790559591434198318989165083446252503009352151258259161117) (2807267786697119277922692298644793387450816234707041304139553213849263818639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2807267786697119277922692298644793387450816234707041304139553213849263818639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14036338933485596389613461493223966937254081173535206520697766069246319093195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2807267786697119277922692298644793387450816234707041304139553213849263818639 + (12426464171310790559591434198318989165083446252503009352151258259161117 : Int) * 5) * (14036338933485596389613461493223966937254081173535206520697766069246319093195 : Int) = (2807329919017975831875490255815784982396641651938303819186313970140559624224 : Int) * 5 * 2807267786697119277922692298644793387450816234707041304139553213849263818639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH3)) = N3.frac (2807329919017975831875490255815784982396641651938303819186313970140559624224) (14036338933485596389613461493223966937254081173535206520697766069246319093195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14036338933485596389613461493223966937254081173535206520697766069246319093195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14036338933485596389613461493223966937254081173535206520697766069246319093195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2807329919017975831875490255815784982396641651938303819186313970140559624224 : Int) * 14036338933485596389613461493223966937254081173535206520697766069246319093195 = (2807329919017975831875490255815784982396641651938303819186313970140559624224 : Int) * 14036338933485596389613461493223966937254081173535206520697766069246319093195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH3)) = q11EdgeS000G009082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 2 3 q11EdgeS000G009082P06LogH3 q11EdgeS000G009082P06LogH2 q11EdgeS000G009082P06LogH3_exact hBridge32
theorem q11EdgeS000G009082P06LogH1_exact : hsum (q11EdgeS000G009082P06LogY ^ 2) 1 5 = q11EdgeS000G009082P06LogH1 := by
  have hBridge1 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt2 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge6 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge8 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogH1 = N3.frac (22375811243069914185513536052937856054812372397302757656070765228838678368827523930658811571453181529) (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P06LogH2 = N3.frac (2807329919017975831875490255815784982396641651938303819186313970140559624224) (14036338933485596389613461493223966937254081173535206520697766069246319093195) := rfl
  have hInt19 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14036338933485596389613461493223966937254081173535206520697766069246319093195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148179944345071347361 : Int) * (2807329919017975831875490255815784982396641651938303819186313970140559624224 : Int) * (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 : Int) = (415989991158337311403043499363538927174354835859764153137857425793439281613753395541531534072864 : Int) * 4782314396747546316859041 * 14036338933485596389613461493223966937254081173535206520697766069246319093195 := rfl
  have hBridge23 : ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH2) = N3.frac (415989991158337311403043499363538927174354835859764153137857425793439281613753395541531534072864) (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 + (415989991158337311403043499363538927174354835859764153137857425793439281613753395541531534072864 : Int) * 3) * (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 : Int) = (22375811243069914185513536052937856054812372397302757656070765228838678368827523930658811571453181529 : Int) * 3 * 67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH2)) = N3.frac (22375811243069914185513536052937856054812372397302757656070765228838678368827523930658811571453181529) (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22375811243069914185513536052937856054812372397302757656070765228838678368827523930658811571453181529 : Int) * 67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 = (22375811243069914185513536052937856054812372397302757656070765228838678368827523930658811571453181529 : Int) * 67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH2)) = q11EdgeS000G009082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 1 4 q11EdgeS000G009082P06LogH2 q11EdgeS000G009082P06LogH1 q11EdgeS000G009082P06LogH2_exact hBridge32
theorem q11EdgeS000G009082P06LogH0_exact : hsum (q11EdgeS000G009082P06LogY ^ 2) 0 6 = q11EdgeS000G009082P06LogH0 := by
  have hBridge1 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt2 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge6 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge8 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P06LogH0 = N3.frac (321021840201610399094597670493139965792536737273698781646276109006802687881914789633366472469714620638759819578110679648165764) (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P06LogH1 = N3.frac (22375811243069914185513536052937856054812372397302757656070765228838678368827523930658811571453181529) (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995) := rfl
  have hInt19 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148179944345071347361 : Int) * (22375811243069914185513536052937856054812372397302757656070765228838678368827523930658811571453181529 : Int) * (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 : Int) = (3315646464673921606035748945484115339172874083576245591712285438267659744404546079745521966338391282937421450942148094969 : Int) * 4782314396747546316859041 * 67126185759236267544606399028315477547655594127400693675752882114238654788637730531789810119757325995 := rfl
  have hBridge23 : ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH1) = N3.frac (3315646464673921606035748945484115339172874083576245591712285438267659744404546079745521966338391282937421450942148094969) (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 + (3315646464673921606035748945484115339172874083576245591712285438267659744404546079745521966338391282937421450942148094969 : Int) * 1) * (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 : Int) = (321021840201610399094597670493139965792536737273698781646276109006802687881914789633366472469714620638759819578110679648165764 : Int) * 1 * 321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH1)) = N3.frac (321021840201610399094597670493139965792536737273698781646276109006802687881914789633366472469714620638759819578110679648165764) (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (321021840201610399094597670493139965792536737273698781646276109006802687881914789633366472469714620638759819578110679648165764 : Int) * 321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 = (321021840201610399094597670493139965792536737273698781646276109006802687881914789633366472469714620638759819578110679648165764 : Int) * 321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P06LogY ^ 2) * q11EdgeS000G009082P06LogH1)) = q11EdgeS000G009082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 0 5 q11EdgeS000G009082P06LogH1 q11EdgeS000G009082P06LogH0 q11EdgeS000G009082P06LogH1_exact hBridge32
theorem q11EdgeS000G009082P06LogP0_exact : (q11EdgeS000G009082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P06LogP0 := by
  have hBridge1 : q11EdgeS000G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P06LogP1_exact : (q11EdgeS000G009082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P06LogP1 := by
  have hBridge1 : q11EdgeS000G009082P06LogP1 = N3.frac (148179944345071347361) (4782314396747546316859041) := rfl
  have hBridge2 : q11EdgeS000G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt4 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge8 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge10 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (148179944345071347361 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 1 * 4782314396747546316859041 := rfl
  have hBridge15 : (q11EdgeS000G009082P06LogP0 * (q11EdgeS000G009082P06LogY ^ 2)) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148179944345071347361 : Int) * 4782314396747546316859041 = (148179944345071347361 : Int) * 4782314396747546316859041 := rfl
  have hBridge19 : (q11EdgeS000G009082P06LogP0 * (q11EdgeS000G009082P06LogY ^ 2)) = q11EdgeS000G009082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 0 q11EdgeS000G009082P06LogP0 q11EdgeS000G009082P06LogP1 q11EdgeS000G009082P06LogP0_exact hBridge19
theorem q11EdgeS000G009082P06LogP2_exact : (q11EdgeS000G009082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P06LogP2 := by
  have hBridge1 : q11EdgeS000G009082P06LogP2 = N3.frac (21957295906108441974989290337535921664321) (22870530989338847842142364049957989726423863439681) := rfl
  have hBridge2 : q11EdgeS000G009082P06LogP1 = N3.frac (148179944345071347361) (4782314396747546316859041) := rfl
  have hBridge3 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt4 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge8 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge10 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge9.trans hBridge8
  have hInt11 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22870530989338847842142364049957989726423863439681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148179944345071347361 : Int) * (148179944345071347361 : Int) * (22870530989338847842142364049957989726423863439681 : Int) = (21957295906108441974989290337535921664321 : Int) * 4782314396747546316859041 * 4782314396747546316859041 := rfl
  have hBridge15 : (q11EdgeS000G009082P06LogP1 * (q11EdgeS000G009082P06LogY ^ 2)) = N3.frac (21957295906108441974989290337535921664321) (22870530989338847842142364049957989726423863439681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22870530989338847842142364049957989726423863439681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22870530989338847842142364049957989726423863439681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21957295906108441974989290337535921664321 : Int) * 22870530989338847842142364049957989726423863439681 = (21957295906108441974989290337535921664321 : Int) * 22870530989338847842142364049957989726423863439681 := rfl
  have hBridge19 : (q11EdgeS000G009082P06LogP1 * (q11EdgeS000G009082P06LogY ^ 2)) = q11EdgeS000G009082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 1 q11EdgeS000G009082P06LogP1 q11EdgeS000G009082P06LogP2 q11EdgeS000G009082P06LogP1_exact hBridge19
theorem q11EdgeS000G009082P06LogP3_exact : (q11EdgeS000G009082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P06LogP3 := by
  have hBridge1 : q11EdgeS000G009082P06LogP3 = N3.frac (3253630885335411872506171865301856250526211539468197031206881) (109374069611576075763221777869277664446135697456118492369073501838283005921) := rfl
  have hBridge2 : q11EdgeS000G009082P06LogP2 = N3.frac (21957295906108441974989290337535921664321) (22870530989338847842142364049957989726423863439681) := rfl
  have hBridge3 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt4 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge8 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge10 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge9.trans hBridge8
  have hInt11 : (22870530989338847842142364049957989726423863439681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109374069611576075763221777869277664446135697456118492369073501838283005921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21957295906108441974989290337535921664321 : Int) * (148179944345071347361 : Int) * (109374069611576075763221777869277664446135697456118492369073501838283005921 : Int) = (3253630885335411872506171865301856250526211539468197031206881 : Int) * 22870530989338847842142364049957989726423863439681 * 4782314396747546316859041 := rfl
  have hBridge15 : (q11EdgeS000G009082P06LogP2 * (q11EdgeS000G009082P06LogY ^ 2)) = N3.frac (3253630885335411872506171865301856250526211539468197031206881) (109374069611576075763221777869277664446135697456118492369073501838283005921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109374069611576075763221777869277664446135697456118492369073501838283005921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109374069611576075763221777869277664446135697456118492369073501838283005921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3253630885335411872506171865301856250526211539468197031206881 : Int) * 109374069611576075763221777869277664446135697456118492369073501838283005921 = (3253630885335411872506171865301856250526211539468197031206881 : Int) * 109374069611576075763221777869277664446135697456118492369073501838283005921 := rfl
  have hBridge19 : (q11EdgeS000G009082P06LogP2 * (q11EdgeS000G009082P06LogY ^ 2)) = q11EdgeS000G009082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 2 q11EdgeS000G009082P06LogP2 q11EdgeS000G009082P06LogP3 q11EdgeS000G009082P06LogP2_exact hBridge19
theorem q11EdgeS000G009082P06LogP4_exact : (q11EdgeS000G009082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P06LogP4 := by
  have hBridge1 : q11EdgeS000G009082P06LogP4 = N3.frac (482122843508406545902953557906385279646966137793970607036398657962642590604391041) (523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761) := rfl
  have hBridge2 : q11EdgeS000G009082P06LogP3 = N3.frac (3253630885335411872506171865301856250526211539468197031206881) (109374069611576075763221777869277664446135697456118492369073501838283005921) := rfl
  have hBridge3 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt4 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge8 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge10 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge9.trans hBridge8
  have hInt11 : (109374069611576075763221777869277664446135697456118492369073501838283005921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3253630885335411872506171865301856250526211539468197031206881 : Int) * (148179944345071347361 : Int) * (523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761 : Int) = (482122843508406545902953557906385279646966137793970607036398657962642590604391041 : Int) * 109374069611576075763221777869277664446135697456118492369073501838283005921 * 4782314396747546316859041 := rfl
  have hBridge15 : (q11EdgeS000G009082P06LogP3 * (q11EdgeS000G009082P06LogY ^ 2)) = N3.frac (482122843508406545902953557906385279646966137793970607036398657962642590604391041) (523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482122843508406545902953557906385279646966137793970607036398657962642590604391041 : Int) * 523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761 = (482122843508406545902953557906385279646966137793970607036398657962642590604391041 : Int) * 523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761 := rfl
  have hBridge19 : (q11EdgeS000G009082P06LogP3 * (q11EdgeS000G009082P06LogY ^ 2)) = q11EdgeS000G009082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 3 q11EdgeS000G009082P06LogP3 q11EdgeS000G009082P06LogP4 q11EdgeS000G009082P06LogP3_exact hBridge19
theorem q11EdgeS000G009082P06LogP5_exact : (q11EdgeS000G009082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P06LogP5 := by
  have hBridge1 : q11EdgeS000G009082P06LogP5 = N3.frac (71440936118563224704095486770053206556676884821162223672807380690660685240074860553422439840787392801) (2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201) := rfl
  have hBridge2 : q11EdgeS000G009082P06LogP4 = N3.frac (482122843508406545902953557906385279646966137793970607036398657962642590604391041) (523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761) := rfl
  have hBridge3 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt4 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge8 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge10 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge9.trans hBridge8
  have hInt11 : (523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482122843508406545902953557906385279646966137793970607036398657962642590604391041 : Int) * (148179944345071347361 : Int) * (2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201 : Int) = (71440936118563224704095486770053206556676884821162223672807380690660685240074860553422439840787392801 : Int) * 523061187734308578269660252168692032838874759434291119551321159331729777573800497650310208725381761 * 4782314396747546316859041 := rfl
  have hBridge15 : (q11EdgeS000G009082P06LogP4 * (q11EdgeS000G009082P06LogY ^ 2)) = N3.frac (71440936118563224704095486770053206556676884821162223672807380690660685240074860553422439840787392801) (2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71440936118563224704095486770053206556676884821162223672807380690660685240074860553422439840787392801 : Int) * 2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201 = (71440936118563224704095486770053206556676884821162223672807380690660685240074860553422439840787392801 : Int) * 2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201 := rfl
  have hBridge19 : (q11EdgeS000G009082P06LogP4 * (q11EdgeS000G009082P06LogY ^ 2)) = q11EdgeS000G009082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 4 q11EdgeS000G009082P06LogP4 q11EdgeS000G009082P06LogP5 q11EdgeS000G009082P06LogP4_exact hBridge19
theorem q11EdgeS000G009082P06LogP6_exact : (q11EdgeS000G009082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P06LogP6 := by
  have hBridge1 : q11EdgeS000G009082P06LogP6 = N3.frac (10586113938008496080276027392346455179130223591065200374714730042259274534227456797678104027624916216830655100983421748161) (11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241) := rfl
  have hBridge2 : q11EdgeS000G009082P06LogP5 = N3.frac (71440936118563224704095486770053206556676884821162223672807380690660685240074860553422439840787392801) (2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201) := rfl
  have hBridge3 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hInt4 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge8 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge10 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge9.trans hBridge8
  have hInt11 : (2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71440936118563224704095486770053206556676884821162223672807380690660685240074860553422439840787392801 : Int) * (148179944345071347361 : Int) * (11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241 : Int) = (10586113938008496080276027392346455179130223591065200374714730042259274534227456797678104027624916216830655100983421748161 : Int) * 2501443048481655001347986764240476480601539462854144457667670623802839638094834169511325145047389212318001679142803149351201 * 4782314396747546316859041 := rfl
  have hBridge15 : (q11EdgeS000G009082P06LogP5 * (q11EdgeS000G009082P06LogY ^ 2)) = N3.frac (10586113938008496080276027392346455179130223591065200374714730042259274534227456797678104027624916216830655100983421748161) (11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10586113938008496080276027392346455179130223591065200374714730042259274534227456797678104027624916216830655100983421748161 : Int) * 11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241 = (10586113938008496080276027392346455179130223591065200374714730042259274534227456797678104027624916216830655100983421748161 : Int) * 11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241 := rfl
  have hBridge19 : (q11EdgeS000G009082P06LogP5 * (q11EdgeS000G009082P06LogY ^ 2)) = q11EdgeS000G009082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06LogY ^ 2) 5 q11EdgeS000G009082P06LogP5 q11EdgeS000G009082P06LogP6 q11EdgeS000G009082P06LogP5_exact hBridge19
def q11EdgeS000G009082P06LogPositive : QI := ⟨((749882580349 : Rat) / 1099511627776), ((749882580351 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P06LogPositive_exact : logPos q11EdgeS000G009082P06LogArgument q11EdgeS000G009082P06LogK = q11EdgeS000G009082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P06LogArgument q11EdgeS000G009082P06LogK q11EdgeS000G009082P06LogDown q11EdgeS000G009082P06LogUp q11EdgeS000G009082P06LogY q11EdgeS000G009082P06LogH0 q11EdgeS000G009082P06LogP6 q11EdgeS000G009082P06LogPositive
    q11EdgeS000G009082P06LogDown_exact q11EdgeS000G009082P06LogUp_exact q11EdgeS000G009082P06LogY_exact q11EdgeS000G009082P06LogH0_exact q11EdgeS000G009082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P06LogDown = N3.frac (1087338709295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P06LogUp = N3.frac (67958669331) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G009082P06LogY = N3.frac (-12172918481) (2186850337071) := rfl
  have hBridge7 : q11EdgeS000G009082P06LogH0 = N3.frac (321021840201610399094597670493139965792536737273698781646276109006802687881914789633366472469714620638759819578110679648165764) (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795) := rfl
  have hBridge8 : q11EdgeS000G009082P06LogP6 = N3.frac (10586113938008496080276027392346455179130223591065200374714730042259274534227456797678104027624916216830655100983421748161) (11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087338709295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087338709294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186850337071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186850337070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12172918481 : Int) * 1 < (0 : Int) * 2186850337071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12172918480 rfl
  have hBridge16 : q11EdgeS000G009082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082P06LogY) = N3.frac (12172918481) (2186850337071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12172918481) (2186850337071))
  have hInt18 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12172918481 : Int) * (321021840201610399094597670493139965792536737273698781646276109006802687881914789633366472469714620638759819578110679648165764 : Int) * (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 : Int) = (-3907772691394811993100413650405491873315678261030449454329138052157678994038235288395233946972366818369463432662609115352627606347084484 : Int) * 2186850337071 * 321018524555145725172991634744194481677197564399615205400684396721364420222170385087286726947748282247476882156659737500070795 := rfl
  have hBridge22 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0) = N3.frac (-3907772691394811993100413650405491873315678261030449454329138052157678994038235288395233946972366818369463432662609115352627606347084484) (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3907772691394811993100413650405491873315678261030449454329138052157678994038235288395233946972366818369463432662609115352627606347084484 : Int) * (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 : Int) = (-7815545382789623986200827300810983746631356522060898908658276104315357988076470576790467893944733636738926865325218230705255212694168968 : Int) * 1 * 702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) = N3.frac (-7815545382789623986200827300810983746631356522060898908658276104315357988076470576790467893944733636738926865325218230705255212694168968) (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26160606324340578610216896941637682620649843722693083251640369069005856291721566286971161057346077069664075408842016189504467749235392298849188761375787272352111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12172918481 : Int) * (10586113938008496080276027392346455179130223591065200374714730042259274534227456797678104027624916216830655100983421748161 : Int) * (26160606324340578610216896941637682620649843722693083251640369069005856291721566286971161057346077069664075408842016189504467749235392298849188761375787272352111 : Int) = (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441 : Int) * 2186850337071 * 11962687103397889192576989235896080612717861542067711733925375404369592503124883584225496233794652604552999675129918693000271614852796857947321058241 := rfl
  have hBridge32 : ((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) = N3.frac (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441) (26160606324340578610216896941637682620649843722693083251640369069005856291721566286971161057346077069664075408842016189504467749235392298849188761375787272352111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186850337071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12172918481 : Int) * (-12172918481 : Int) * (4782314396747546316859041 : Int) = (148179944345071347361 : Int) * 2186850337071 * 2186850337071 := rfl
  have hBridge37 : (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) = N3.frac (148179944345071347361) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082P06LogY ^ 2) = (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogY) := pow_two q11EdgeS000G009082P06LogY
  have hBridge39 : (q11EdgeS000G009082P06LogY ^ 2) = N3.frac (148179944345071347361) (4782314396747546316859041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782314396747546316859041 - (148179944345071347361 : Int) * 1) * (4782314396747546316859041 : Int) = (4782166216803201245511680 : Int) * 1 * 4782314396747546316859041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2)) = N3.frac (4782166216803201245511680) (4782314396747546316859041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26160606324340578610216896941637682620649843722693083251640369069005856291721566286971161057346077069664075408842016189504467749235392298849188761375787272352111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782314396747546316859041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26159795738321430537908854803182115044120246866755743634186766416426018381184453513844860976846062696835055674693614611010370694027124166720244086146438822625280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4782166216803201245511680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441 : Int) * 4782314396747546316859041 * (26159795738321430537908854803182115044120246866755743634186766416426018381184453513844860976846062696835055674693614611010370694027124166720244086146438822625280 : Int) = (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441 : Int) * 26160606324340578610216896941637682620649843722693083251640369069005856291721566286971161057346077069664075408842016189504467749235392298849188761375787272352111 * (4782166216803201245511680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))) = N3.frac (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441) (26159795738321430537908854803182115044120246866755743634186766416426018381184453513844860976846062696835055674693614611010370694027124166720244086146438822625280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26159795738321430537908854803182115044120246866755743634186766416426018381184453513844860976846062696835055674693614611010370694027124166720244086146438822625280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441 : Int) * (13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640 : Int) = (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441 : Int) * 1 * 26159795738321430537908854803182115044120246866755743634186766416426018381184453513844860976846062696835055674693614611010370694027124166720244086146438822625280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2)))) = N3.frac (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441) (13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G009082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G009082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G009082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((67958669331 : Int) * 1099511627776 - (1087338709295 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G009082P06LogUp - q11EdgeS000G009082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087338709295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087338709295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087338709295 : Int) = (1 : Int) * 1099511627776 * (1087338709295 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082P06LogUp - q11EdgeS000G009082P06LogDown) / q11EdgeS000G009082P06LogDown) = N3.frac (1) (1087338709295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7815545382789623986200827300810983746631356522060898908658276104315357988076470576790467893944733636738926865325218230705255212694168968 : Int) * 13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640 - (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441 : Int) * 702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445) * (1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280 : Int) = (-11212571128640635034388759708758395849092415271126501853851261274570755602009303999798208198767910180797794974371164695676233153614769841348891140576885340348829 : Int) * 702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 * 13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) = N3.frac (-11212571128640635034388759708758395849092415271126501853851261274570755602009303999798208198767910180797794974371164695676233153614769841348891140576885340348829) (1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11212571128640635034388759708758395849092415271126501853851261274570755602009303999798208198767910180797794974371164695676233153614769841348891140576885340348829 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280) * (96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 : Int) = (65507134655281057693162722790679465120107347799696807203610292069021623653287362255889692742282406616044111902883702531109584069212656590141655177360228074503076368245313950451 : Int) * 1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) + ((q11EdgeS000G009082P06LogK : Rat) * L2.lo)) = N3.frac (65507134655281057693162722790679465120107347799696807203610292069021623653287362255889692742282406616044111902883702531109584069212656590141655177360228074503076368245313950451) (96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (201430427185075015141898181984502285839725900874019225983238101406480341535120292056605429521714682765629928695140832504779854344008856083745879463327578934214656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7815545382789623986200827300810983746631356522060898908658276104315357988076470576790467893944733636738926865325218230705255212694168968 : Int) * 13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640 + (128863901997955310270608113425556402204872464257339764117333062434343833971350075910084870406915877151934484726098015872806364663441 : Int) * 702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445) * (201430427185075015141898181984502285839725900874019225983238101406480341535120292056605429521714682765629928695140832504779854344008856083745879463327578934214656 : Int) = (-2242514225728127006877751937782670988281459497890570477263115067004079221275796065145783316775791949841976656843618930602237614443371838705959339232941036435783 : Int) * 702019468629455519422081486225805017116157627121958741673183572584206069629879795335326850582507670037356065183571492379484196932112941445 * 13079897869160715268954427401591057522060123433377871817093383208213009190592226756922430488423031348417527837346807305505185347013562083360122043073219411312640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) = N3.frac (-2242514225728127006877751937782670988281459497890570477263115067004079221275796065145783316775791949841976656843618930602237614443371838705959339232941036435783) (201430427185075015141898181984502285839725900874019225983238101406480341535120292056605429521714682765629928695140832504779854344008856083745879463327578934214656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (201430427185075015141898181984502285839725900874019225983238101406480341535120292056605429521714682765629928695140832504779854344008856083745879463327578934214656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087338709295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2242514225728127006877751937782670988281459497890570477263115067004079221275796065145783316775791949841976656843618930602237614443371838705959339232941036435783 : Int) * 1087338709295 + (1 : Int) * 201430427185075015141898181984502285839725900874019225983238101406480341535120292056605429521714682765629928695140832504779854344008856083745879463327578934214656) * (1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280 : Int) = (-11212571127714380751968901441784922464145399652974403569674620332463682399538832170792074585939329000520716233728360489062434010009535694878481921426384393887331 : Int) * 201430427185075015141898181984502285839725900874019225983238101406480341535120292056605429521714682765629928695140832504779854344008856083745879463327578934214656 * 1087338709295 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) + ((q11EdgeS000G009082P06LogUp - q11EdgeS000G009082P06LogDown) / q11EdgeS000G009082P06LogDown)) = N3.frac (-11212571127714380751968901441784922464145399652974403569674620332463682399538832170792074585939329000520716233728360489062434010009535694878481921426384393887331) (1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11212571127714380751968901441784922464145399652974403569674620332463682399538832170792074585939329000520716233728360489062434010009535694878481921426384393887331 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280) * (96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 : Int) = (65507134655369392185219284299134631790015538195822086602850334798063406922443499945102352131826338828927117606643027331643064597765755107463652675955517803323898835793363676429 : Int) * 1007152135925375075709490909922511429198629504370096129916190507032401707675601460283027147608573413828149643475704162523899271720044280418729397316637894671073280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) + ((q11EdgeS000G009082P06LogUp - q11EdgeS000G009082P06LogDown) / q11EdgeS000G009082P06LogDown)) + ((q11EdgeS000G009082P06LogK : Rat) * L2.hi)) = N3.frac (65507134655369392185219284299134631790015538195822086602850334798063406922443499945102352131826338828927117606643027331643064597765755107463652675955517803323898835793363676429) (96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749882580349 : Int) * 96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 ≤ (65507134655281057693162722790679465120107347799696807203610292069021623653287362255889692742282406616044111902883702531109584069212656590141655177360228074503076368245313950451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73681528497335074956226818703276692355240569436556127443315377410119649984170845775490988833511875342559453781017292728065771358042285926122334416368624897043538544540019326976 rfl
  have hInt115 : (65507134655281057693162722790679465120107347799696807203610292069021623653287362255889692742282406616044111902883702531109584069212656590141655177360228074503076368245313950451 : Int) * 1099511627776 < ((749882580349 : Int)+1) * 96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22367983977237590802811239570278245884679999446395239926926789779707478204496590851232028630989831145873396434484889519467957405542259249308859633145944830956461455459980673023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) + ((q11EdgeS000G009082P06LogK : Rat) * L2.lo))) = N3.frac (749882580349) 1099511627776 := root129_rdn_cert (749882580349 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749882580351 : Int)-1) * 96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 < (65507134655369392185219284299134631790015538195822086602850334798063406922443499945102352131826338828927117606643027331643064597765755107463652675955517803323898835793363676429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74756817172638495220195052777857453033556196034823518441597641207960206362897730372067353019805528042034257538768799616750239423659342762998423548970187505912628248801552891903 rfl
  have hInt119 : (65507134655369392185219284299134631790015538195822086602850334798063406922443499945102352131826338828927117606643027331643064597765755107463652675955517803323898835793363676429 : Int) * 1099511627776 ≤ (749882580351 : Int) * 96049512474572665759038058273554938239920568882951367370242167189827128188667436626723017464501706488432850215502182247533728763584545175431194049514569728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21292695301934170538843005495697485206364372848127848928644525981866921825769706254655664444696178446398592676733382630783489339925202412432770500544382222087371751198447108096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) + ((q11EdgeS000G009082P06LogUp - q11EdgeS000G009082P06LogDown) / q11EdgeS000G009082P06LogDown)) + ((q11EdgeS000G009082P06LogK : Rat) * L2.hi))) = N3.frac (749882580351) 1099511627776 := root129_rup_cert (749882580351 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082P06LogPositive.lo = N3.frac (749882580349) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G009082P06LogPositive.hi = N3.frac (749882580351) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749882580349 : Int) * 1099511627776 = (749882580349 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) + ((q11EdgeS000G009082P06LogK : Rat) * L2.lo))) = q11EdgeS000G009082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749882580351 : Int) * 1099511627776 = (749882580351 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082P06LogY * q11EdgeS000G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P06LogY) * q11EdgeS000G009082P06LogP6) / ((1 : Rat) - (q11EdgeS000G009082P06LogY ^ 2))))) + ((q11EdgeS000G009082P06LogUp - q11EdgeS000G009082P06LogDown) / q11EdgeS000G009082P06LogDown)) + ((q11EdgeS000G009082P06LogK : Rat) * L2.hi))) = q11EdgeS000G009082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082P06LogValue : QI := ⟨((749882580349 : Rat) / 1099511627776), ((749882580351 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P06LogValue_exact : logI q11EdgeS000G009082P06LogArgument = q11EdgeS000G009082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P06LogArgument q11EdgeS000G009082P06LogK q11EdgeS000G009082P06LogPositive q11EdgeS000G009082P06LogValue q11EdgeS000G009082P06LogK_exact q11EdgeS000G009082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P06LogArgument = N3.frac (3090730654923965950298641611205612143216321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (3090730654923965950298641611205612143216321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3090730654923965950298641611205612143216320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P06LogPositive.lo = N3.frac (749882580349) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082P06LogPositive.hi = N3.frac (749882580351) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082P06LogValue.lo = N3.frac (749882580349) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082P06LogValue.hi = N3.frac (749882580351) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749882580349 : Int) * 1099511627776 = (749882580349 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082P06LogPositive.lo = q11EdgeS000G009082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749882580351 : Int) * 1099511627776 = (749882580351 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082P06LogPositive.hi = q11EdgeS000G009082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P06AtanMagnitude : Rat := ((585974554874934805963 : Rat) / 6952571675000000000)
def q11EdgeS000G009082P06AtanReduced : Rat := ((6952571675000000000 : Rat) / 585974554874934805963)
def q11EdgeS000G009082P06AtanRatio : Rat := ((6952571675000000000 : Rat) / 585974554874934805963)
def q11EdgeS000G009082P06AtanDown : Rat := ((407677333 : Rat) / 34359738368)
def q11EdgeS000G009082P06AtanUp : Rat := ((13045674657 : Rat) / 1099511627776)
def q11EdgeS000G009082P06AtanIndex : Nat := 0
theorem q11EdgeS000G009082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P06AtanArgument = q11EdgeS000G009082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P06AtanArgument = N3.frac (585974554874934805963) (6952571675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6952571675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6952571674999999999 rfl
  have hInt5 : (0 : Int) * 6952571675000000000 ≤ (585974554874934805963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585974554874934805963 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P06AtanMagnitude = N3.frac (585974554874934805963) (6952571675000000000) := rfl
  have hInt8 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585974554874934805963 : Int) * 6952571675000000000 = (585974554874934805963 : Int) * 6952571675000000000 := rfl
  have hBridge11 : q11EdgeS000G009082P06AtanArgument = q11EdgeS000G009082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P06AtanMagnitude = q11EdgeS000G009082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P06AtanMagnitude = N3.frac (585974554874934805963) (6952571675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6952571675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6952571674999999999 rfl
  have hInt5 : (1 : Int) * 6952571675000000000 < (585974554874934805963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579021983199934805962 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6952571675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6952571675000000000 * (585974554874934805963 : Int) = (6952571675000000000 : Int) * 1 * (585974554874934805963 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P06AtanMagnitude) = N3.frac (6952571675000000000) (585974554874934805963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P06AtanReduced = N3.frac (6952571675000000000) (585974554874934805963) := rfl
  have hInt14 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6952571675000000000 : Int) * 585974554874934805963 = (6952571675000000000 : Int) * 585974554874934805963 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P06AtanMagnitude) = q11EdgeS000G009082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P06AtanIndex_exact : atIdx q11EdgeS000G009082P06AtanReduced = q11EdgeS000G009082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P06AtanReduced = N3.frac (6952571675000000000) (585974554874934805963) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (585974554874934805963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585974554874934805962 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6952571675000000000 : Int) * 8 < (1 : Int) * 585974554874934805963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530353981474934805962 rfl
  have hBridge13 : q11EdgeS000G009082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P06AtanIndex]
theorem q11EdgeS000G009082P06AtanRatio_exact : (q11EdgeS000G009082P06AtanReduced - (q11EdgeS000G009082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P06AtanReduced * ((q11EdgeS000G009082P06AtanIndex : Rat) / 4)) = q11EdgeS000G009082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P06AtanReduced = N3.frac (6952571675000000000) (585974554874934805963) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6952571675000000000 : Int) * 1 - (0 : Int) * 585974554874934805963) * (585974554874934805963 : Int) = (6952571675000000000 : Int) * 585974554874934805963 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P06AtanReduced - ((q11EdgeS000G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (6952571675000000000) (585974554874934805963) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6952571675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 585974554874934805963 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P06AtanReduced * ((q11EdgeS000G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P06AtanReduced * ((q11EdgeS000G009082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6952571675000000000 : Int) * 1 * (585974554874934805963 : Int) = (6952571675000000000 : Int) * 585974554874934805963 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P06AtanReduced - ((q11EdgeS000G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P06AtanReduced * ((q11EdgeS000G009082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6952571675000000000) (585974554874934805963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P06AtanRatio = N3.frac (6952571675000000000) (585974554874934805963) := rfl
  have hInt35 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (585974554874934805963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6952571675000000000 : Int) * 585974554874934805963 = (6952571675000000000 : Int) * 585974554874934805963 := rfl
  have hBridge38 : ((q11EdgeS000G009082P06AtanReduced - ((q11EdgeS000G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P06AtanReduced * ((q11EdgeS000G009082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P06AtanDown_exact : rdn q11EdgeS000G009082P06AtanRatio = q11EdgeS000G009082P06AtanDown := by
  have hBridge1 : q11EdgeS000G009082P06AtanRatio = N3.frac (6952571675000000000) (585974554874934805963) := rfl
  have hInt2 : 0 < (585974554874934805963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13045674656 : Int) * 585974554874934805963 ≤ (6952571675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15742596996213226272 rfl
  have hInt4 : (6952571675000000000 : Int) * 1099511627776 < ((13045674656 : Int)+1) * 585974554874934805963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570231957878721579690 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P06AtanRatio) = N3.frac (13045674656) 1099511627776 := root129_rdn_cert (13045674656 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13045674656 : Int) * 34359738368 = (407677333 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P06AtanRatio) = q11EdgeS000G009082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P06AtanUp_exact : rup q11EdgeS000G009082P06AtanRatio = q11EdgeS000G009082P06AtanUp := by
  have hBridge1 : q11EdgeS000G009082P06AtanRatio = N3.frac (6952571675000000000) (585974554874934805963) := rfl
  have hInt2 : 0 < (585974554874934805963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13045674657 : Int)-1) * 585974554874934805963 < (6952571675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15742596996213226271 rfl
  have hInt4 : (6952571675000000000 : Int) * 1099511627776 ≤ (13045674657 : Int) * 585974554874934805963 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570231957878721579691 rfl
  have hBridge5 : (rup q11EdgeS000G009082P06AtanRatio) = N3.frac (13045674657) 1099511627776 := root129_rup_cert (13045674657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P06AtanUp = N3.frac (13045674657) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13045674657 : Int) * 1099511627776 = (13045674657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P06AtanRatio) = q11EdgeS000G009082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P06AtanH0 : Rat := ((1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891 : Rat) / (495 * 2 ^ 350))
def q11EdgeS000G009082P06AtanH1 : Rat := ((320513295004991388371734861726904930728381902074404871935482053973403375601454894277901 : Rat) / (495 * 2 ^ 280))
def q11EdgeS000G009082P06AtanH2 : Rat := ((162888571995666126077459311014600937251123003632396891696165354251 : Rat) / (495 * 2 ^ 210))
def q11EdgeS000G009082P06AtanH3 : Rat := ((137970754079494574360226239347174897131832975 : Rat) / (693 * 2 ^ 140))
def q11EdgeS000G009082P06AtanH4 : Rat := ((12985012020620946401663 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G009082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P06AtanP1 : Rat := ((166200807841992889 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G009082P06AtanP2 : Rat := ((27622708527331044989074871126566321 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G009082P06AtanP3 : Rat := ((4590916472026325388269951794396445866381308268891369 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G009082P06AtanP4 : Rat := ((763014026385887228214187719803250804178985070372024248058215611475041 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G009082P06AtanP5 : Rat := ((126813547580106135164366583993056393863407947339019132741252619007739877448858322983449 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G009082P06AtanP6 : Rat := ((21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G009082P06AtanH6_exact : hsum (-q11EdgeS000G009082P06AtanDown ^ 2) 6 0 = q11EdgeS000G009082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge8 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (-166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P06AtanH5_exact : hsum (-q11EdgeS000G009082P06AtanDown ^ 2) 5 1 = q11EdgeS000G009082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge8 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (-166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-166200807841992889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH6)) = q11EdgeS000G009082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P06AtanDown ^ 2) 5 0 q11EdgeS000G009082P06AtanH6 q11EdgeS000G009082P06AtanH5 q11EdgeS000G009082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_35306b2a1820361a : q11EdgeS000G009082P06AtanH4 = N3.frac (12985012020620946401663) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanH4_exact : hsum (-q11EdgeS000G009082P06AtanDown ^ 2) 4 2 = q11EdgeS000G009082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge8 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (-166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P06AtanH4 = N3.frac (12985012020620946401663) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_35306b2a1820361a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-166200807841992889 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-166200807841992889 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH5) = N3.frac (-166200807841992889) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-166200807841992889 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12985012020620946401663 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH5)) = N3.frac (12985012020620946401663) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12985012020620946401663 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12985012020620946401663 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH5)) = q11EdgeS000G009082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P06AtanDown ^ 2) 4 1 q11EdgeS000G009082P06AtanH5 q11EdgeS000G009082P06AtanH4 q11EdgeS000G009082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b28b8b83ae8b121 : q11EdgeS000G009082P06AtanH3 = N3.frac (137970754079494574360226239347174897131832975) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanH3_exact : hsum (-q11EdgeS000G009082P06AtanDown ^ 2) 3 3 = q11EdgeS000G009082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge8 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (-166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P06AtanH3 = N3.frac (137970754079494574360226239347174897131832975) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_8b28b8b83ae8b121
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P06AtanH4 = N3.frac (12985012020620946401663) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_35306b2a1820361a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-166200807841992889 : Int) * (12985012020620946401663 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-2158119487665189718002494976691383774407 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH4) = N3.frac (-2158119487665189718002494976691383774407) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-2158119487665189718002494976691383774407 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137970754079494574360226239347174897131832975 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH4)) = N3.frac (137970754079494574360226239347174897131832975) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137970754079494574360226239347174897131832975 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137970754079494574360226239347174897131832975 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH4)) = q11EdgeS000G009082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P06AtanDown ^ 2) 3 2 q11EdgeS000G009082P06AtanH4 q11EdgeS000G009082P06AtanH3 q11EdgeS000G009082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9aff5e1ed540e842 : q11EdgeS000G009082P06AtanH2 = N3.frac (162888571995666126077459311014600937251123003632396891696165354251) (((495 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanH2_exact : hsum (-q11EdgeS000G009082P06AtanDown ^ 2) 2 4 = q11EdgeS000G009082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge8 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (-166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P06AtanH2 = N3.frac (162888571995666126077459311014600937251123003632396891696165354251) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9aff5e1ed540e842
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P06AtanH3 = N3.frac (137970754079494574360226239347174897131832975) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_8b28b8b83ae8b121
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-166200807841992889 : Int) * (137970754079494574360226239347174897131832975 : Int) * (((99 * 2 ^ 210 : Nat) : Int) : Int) = (-3275835826654419176527611715352548433569413065502955069387825 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH3) = N3.frac (-3275835826654419176527611715352548433569413065502955069387825) (((99 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 210 : Nat) : Int) + (-3275835826654419176527611715352548433569413065502955069387825 : Int) * 5) * (((495 * 2 ^ 210 : Nat) : Int) : Int) = (162888571995666126077459311014600937251123003632396891696165354251 : Int) * 5 * ((99 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH3)) = N3.frac (162888571995666126077459311014600937251123003632396891696165354251) (((495 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (162888571995666126077459311014600937251123003632396891696165354251 : Int) * ((495 * 2 ^ 210 : Nat) : Int) = (162888571995666126077459311014600937251123003632396891696165354251 : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH3)) = q11EdgeS000G009082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P06AtanDown ^ 2) 2 3 q11EdgeS000G009082P06AtanH3 q11EdgeS000G009082P06AtanH2 q11EdgeS000G009082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_19344bf8c3db67ea : q11EdgeS000G009082P06AtanH1 = N3.frac (320513295004991388371734861726904930728381902074404871935482053973403375601454894277901) (((495 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanH1_exact : hsum (-q11EdgeS000G009082P06AtanDown ^ 2) 1 5 = q11EdgeS000G009082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge8 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (-166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P06AtanH1 = N3.frac (320513295004991388371734861726904930728381902074404871935482053973403375601454894277901) (((495 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_19344bf8c3db67ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P06AtanH2 = N3.frac (162888571995666126077459311014600937251123003632396891696165354251) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9aff5e1ed540e842
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-166200807841992889 : Int) * (162888571995666126077459311014600937251123003632396891696165354251 : Int) * (((495 * 2 ^ 280 : Nat) : Int) : Int) = (-27072212253908329976352898975688867615226369198149071066993633515831457404507921139 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH2) = N3.frac (-27072212253908329976352898975688867615226369198149071066993633515831457404507921139) (((495 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 280 : Nat) : Int) + (-27072212253908329976352898975688867615226369198149071066993633515831457404507921139 : Int) * 3) * (((495 * 2 ^ 280 : Nat) : Int) : Int) = (320513295004991388371734861726904930728381902074404871935482053973403375601454894277901 : Int) * 3 * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH2)) = N3.frac (320513295004991388371734861726904930728381902074404871935482053973403375601454894277901) (((495 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (320513295004991388371734861726904930728381902074404871935482053973403375601454894277901 : Int) * ((495 * 2 ^ 280 : Nat) : Int) = (320513295004991388371734861726904930728381902074404871935482053973403375601454894277901 : Int) * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH2)) = q11EdgeS000G009082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P06AtanDown ^ 2) 1 4 q11EdgeS000G009082P06AtanH2 q11EdgeS000G009082P06AtanH1 q11EdgeS000G009082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b67d79dcc6ab9dc4 : q11EdgeS000G009082P06AtanH0 = N3.frac (1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891) (((495 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanH0_exact : hsum (-q11EdgeS000G009082P06AtanDown ^ 2) 0 6 = q11EdgeS000G009082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge8 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (-166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P06AtanH0 = N3.frac (1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891) (((495 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_b67d79dcc6ab9dc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P06AtanH1 = N3.frac (320513295004991388371734861726904930728381902074404871935482053973403375601454894277901) (((495 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_19344bf8c3db67ea
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-166200807841992889 : Int) * (320513295004991388371734861726904930728381902074404871935482053973403375601454894277901 : Int) * (((495 * 2 ^ 350 : Nat) : Int) : Int) = (-53269568553928552999594718524283055266788381581296215783352020381028753794205751188107947502346431845989 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH1) = N3.frac (-53269568553928552999594718524283055266788381581296215783352020381028753794205751188107947502346431845989) (((495 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 350 : Nat) : Int) + (-53269568553928552999594718524283055266788381581296215783352020381028753794205751188107947502346431845989 : Int) * 1) * (((495 * 2 ^ 350 : Nat) : Int) : Int) = (1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891 : Int) * 1 * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH1)) = N3.frac (1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891) (((495 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891 : Int) * ((495 * 2 ^ 350 : Nat) : Int) = (1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891 : Int) * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P06AtanDown ^ 2)) * q11EdgeS000G009082P06AtanH1)) = q11EdgeS000G009082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P06AtanDown ^ 2) 0 5 q11EdgeS000G009082P06AtanH1 q11EdgeS000G009082P06AtanH0 q11EdgeS000G009082P06AtanH1_exact hBridge33
theorem q11EdgeS000G009082P06AtanP0_exact : (q11EdgeS000G009082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac41e94dae549520 : q11EdgeS000G009082P06AtanP1 = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanP1_exact : (q11EdgeS000G009082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P06AtanP1 = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ac41e94dae549520
  have hBridge2 : q11EdgeS000G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge10 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (166200807841992889 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P06AtanP0 * (q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166200807841992889 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (166200807841992889 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P06AtanP0 * (q11EdgeS000G009082P06AtanDown ^ 2)) = q11EdgeS000G009082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06AtanDown ^ 2) 0 q11EdgeS000G009082P06AtanP0 q11EdgeS000G009082P06AtanP1 q11EdgeS000G009082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19f8f017b16b4eb7 : q11EdgeS000G009082P06AtanP2 = N3.frac (27622708527331044989074871126566321) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanP2_exact : (q11EdgeS000G009082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P06AtanP2 = N3.frac (27622708527331044989074871126566321) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_19f8f017b16b4eb7
  have hBridge2 : q11EdgeS000G009082P06AtanP1 = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ac41e94dae549520
  have hBridge3 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge10 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166200807841992889 : Int) * (166200807841992889 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (27622708527331044989074871126566321 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P06AtanP1 * (q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (27622708527331044989074871126566321) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27622708527331044989074871126566321 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (27622708527331044989074871126566321 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P06AtanP1 * (q11EdgeS000G009082P06AtanDown ^ 2)) = q11EdgeS000G009082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06AtanDown ^ 2) 1 q11EdgeS000G009082P06AtanP1 q11EdgeS000G009082P06AtanP2 q11EdgeS000G009082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c7ce50b0954c330 : q11EdgeS000G009082P06AtanP3 = N3.frac (4590916472026325388269951794396445866381308268891369) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanP3_exact : (q11EdgeS000G009082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P06AtanP3 = N3.frac (4590916472026325388269951794396445866381308268891369) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9c7ce50b0954c330
  have hBridge2 : q11EdgeS000G009082P06AtanP2 = N3.frac (27622708527331044989074871126566321) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_19f8f017b16b4eb7
  have hBridge3 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge10 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27622708527331044989074871126566321 : Int) * (166200807841992889 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (4590916472026325388269951794396445866381308268891369 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P06AtanP2 * (q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (4590916472026325388269951794396445866381308268891369) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4590916472026325388269951794396445866381308268891369 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (4590916472026325388269951794396445866381308268891369 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P06AtanP2 * (q11EdgeS000G009082P06AtanDown ^ 2)) = q11EdgeS000G009082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06AtanDown ^ 2) 2 q11EdgeS000G009082P06AtanP2 q11EdgeS000G009082P06AtanP3 q11EdgeS000G009082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_72003691f7db7043 : q11EdgeS000G009082P06AtanP4 = N3.frac (763014026385887228214187719803250804178985070372024248058215611475041) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanP4_exact : (q11EdgeS000G009082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P06AtanP4 = N3.frac (763014026385887228214187719803250804178985070372024248058215611475041) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_72003691f7db7043
  have hBridge2 : q11EdgeS000G009082P06AtanP3 = N3.frac (4590916472026325388269951794396445866381308268891369) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9c7ce50b0954c330
  have hBridge3 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge10 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4590916472026325388269951794396445866381308268891369 : Int) * (166200807841992889 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (763014026385887228214187719803250804178985070372024248058215611475041 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P06AtanP3 * (q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (763014026385887228214187719803250804178985070372024248058215611475041) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (763014026385887228214187719803250804178985070372024248058215611475041 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (763014026385887228214187719803250804178985070372024248058215611475041 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P06AtanP3 * (q11EdgeS000G009082P06AtanDown ^ 2)) = q11EdgeS000G009082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06AtanDown ^ 2) 3 q11EdgeS000G009082P06AtanP3 q11EdgeS000G009082P06AtanP4 q11EdgeS000G009082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cba54e0ffa909561 : q11EdgeS000G009082P06AtanP5 = N3.frac (126813547580106135164366583993056393863407947339019132741252619007739877448858322983449) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanP5_exact : (q11EdgeS000G009082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P06AtanP5 = N3.frac (126813547580106135164366583993056393863407947339019132741252619007739877448858322983449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_cba54e0ffa909561
  have hBridge2 : q11EdgeS000G009082P06AtanP4 = N3.frac (763014026385887228214187719803250804178985070372024248058215611475041) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_72003691f7db7043
  have hBridge3 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge10 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (763014026385887228214187719803250804178985070372024248058215611475041 : Int) * (166200807841992889 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (126813547580106135164366583993056393863407947339019132741252619007739877448858322983449 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P06AtanP4 * (q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (126813547580106135164366583993056393863407947339019132741252619007739877448858322983449) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126813547580106135164366583993056393863407947339019132741252619007739877448858322983449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (126813547580106135164366583993056393863407947339019132741252619007739877448858322983449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P06AtanP4 * (q11EdgeS000G009082P06AtanDown ^ 2)) = q11EdgeS000G009082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06AtanDown ^ 2) 4 q11EdgeS000G009082P06AtanP4 q11EdgeS000G009082P06AtanP5 q11EdgeS000G009082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_315427335a326bc3 : q11EdgeS000G009082P06AtanP6 = N3.frac (21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanP6_exact : (q11EdgeS000G009082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P06AtanP6 = N3.frac (21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_315427335a326bc3
  have hBridge2 : q11EdgeS000G009082P06AtanP5 = N3.frac (126813547580106135164366583993056393863407947339019132741252619007739877448858322983449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_cba54e0ffa909561
  have hBridge3 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (407677333 : Int) * (407677333 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (166200807841992889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P06AtanDown ^ 2) = (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanDown) := pow_two q11EdgeS000G009082P06AtanDown
  have hBridge10 : (q11EdgeS000G009082P06AtanDown ^ 2) = N3.frac (166200807841992889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126813547580106135164366583993056393863407947339019132741252619007739877448858322983449 : Int) * (166200807841992889 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P06AtanP5 * (q11EdgeS000G009082P06AtanDown ^ 2)) = N3.frac (21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P06AtanP5 * (q11EdgeS000G009082P06AtanDown ^ 2)) = q11EdgeS000G009082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P06AtanDown ^ 2) 5 q11EdgeS000G009082P06AtanP5 q11EdgeS000G009082P06AtanP6 q11EdgeS000G009082P06AtanP5_exact hBridge19
def q11EdgeS000G009082P06AtanSeries : QI := ⟨((7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Rat) / (6435 * 2 ^ 455)), ((7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Rat) / (6435 * 2 ^ 455))⟩
def q11EdgeS000G009082P06AtanShifted : QI := ⟨((7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Rat) / (6435 * 2 ^ 455)), ((7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Rat) / (6435 * 2 ^ 455))⟩
def q11EdgeS000G009082P06AtanPositive : QI := ⟨((17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193 : Rat) / (122737884521484375 * 2 ^ 455)), ((17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751 : Rat) / (122737884521484375 * 2 ^ 455))⟩
def q11EdgeS000G009082P06AtanValue : QI := ⟨((1714063763649 : Rat) / 1099511627776), ((1714063763651 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4aff5f5e5697526a : q11EdgeS000G009082P06AtanSeries.lo = N3.frac (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e01fa8d5166ce83a : q11EdgeS000G009082P06AtanSeries.hi = N3.frac (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanSeries_exact : atser q11EdgeS000G009082P06AtanRatio = q11EdgeS000G009082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P06AtanRatio q11EdgeS000G009082P06AtanDown q11EdgeS000G009082P06AtanUp q11EdgeS000G009082P06AtanH0 q11EdgeS000G009082P06AtanP6 q11EdgeS000G009082P06AtanSeries
    q11EdgeS000G009082P06AtanDown_exact q11EdgeS000G009082P06AtanUp_exact q11EdgeS000G009082P06AtanH0_exact q11EdgeS000G009082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P06AtanDown = N3.frac (407677333) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G009082P06AtanUp = N3.frac (13045674657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P06AtanH0 = N3.frac (1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891) (((495 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_b67d79dcc6ab9dc4
  have hBridge7 : q11EdgeS000G009082P06AtanP6 = N3.frac (21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_315427335a326bc3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (407677333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 407677333 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (407677333 : Int) * (1135228545346531469694356748456008752639032881256717860034323123476145794910005774243471075842009868412692891 : Int) * (((495 * 2 ^ 385 : Nat) : Int) : Int) = (462806945712343510365565684361097516100537636730044425512260139438984806788076129058178380861911312514167581150939703 : Int) * 34359738368 * ((495 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanH0) = N3.frac (462806945712343510365565684361097516100537636730044425512260139438984806788076129058178380861911312514167581150939703) (((495 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (407677333 : Int) * (21076514053122642101281327577148764967982957626931211415576889473031689035224567282186040563872322694161 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (8592417038114059053763887509351360246391122554799325244361540956801334410365694645680663426909284668470931152613 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanP6) = N3.frac (8592417038114059053763887509351360246391122554799325244361540956801334410365694645680663426909284668470931152613) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8592417038114059053763887509351360246391122554799325244361540956801334410365694645680663426909284668470931152613 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (8592417038114059053763887509351360246391122554799325244361540956801334410365694645680663426909284668470931152613 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanP6) / (13 : Rat)) = N3.frac (8592417038114059053763887509351360246391122554799325244361540956801334410365694645680663426909284668470931152613) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((462806945712343510365565684361097516100537636730044425512260139438984806788076129058178380861911312514167581150939703 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (8592417038114059053763887509351360246391122554799325244361540956801334410365694645680663426909284668470931152613 : Int) * ((495 * 2 ^ 385 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Int) * ((495 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanH0) - ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanP6) / (13 : Rat))) = N3.frac (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((462806945712343510365565684361097516100537636730044425512260139438984806788076129058178380861911312514167581150939703 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (8592417038114059053763887509351360246391122554799325244361540956801334410365694645680663426909284668470931152613 : Int) * ((495 * 2 ^ 385 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (7103018027531537969729859996138877746583219203722669505078380076934010892135246298151548655456750995241547506967332479606258376462519303371 : Int) * ((495 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanH0) + ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanP6) / (13 : Rat))) = N3.frac (7103018027531537969729859996138877746583219203722669505078380076934010892135246298151548655456750995241547506967332479606258376462519303371) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13045674657 : Int) * 34359738368 - (407677333 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G009082P06AtanUp - q11EdgeS000G009082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((7103018027531537969729859996138877746583219203722669505078380076934010892135246298151548655456750995241547506967332479606258376462519303371 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 455 : Nat) : Int)) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanH0) + ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P06AtanUp - q11EdgeS000G009082P06AtanDown)) = N3.frac (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P06AtanSeries.lo = N3.frac (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4aff5f5e5697526a
  have hBridge52 : q11EdgeS000G009082P06AtanSeries.hi = N3.frac (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e01fa8d5166ce83a
  have hInt53 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanH0) - ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanP6) / (13 : Rat))) = q11EdgeS000G009082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanH0) + ((q11EdgeS000G009082P06AtanDown * q11EdgeS000G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P06AtanUp - q11EdgeS000G009082P06AtanDown)) = q11EdgeS000G009082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7f0f6c74348b8f14 : q11EdgeS000G009082P06AtanShifted.lo = N3.frac (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a1f2455bf1517ce : q11EdgeS000G009082P06AtanShifted.hi = N3.frac (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451) (((6435 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanShifted_exact : atanS q11EdgeS000G009082P06AtanReduced = q11EdgeS000G009082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P06AtanReduced q11EdgeS000G009082P06AtanRatio q11EdgeS000G009082P06AtanIndex q11EdgeS000G009082P06AtanSeries q11EdgeS000G009082P06AtanShifted
    q11EdgeS000G009082P06AtanIndex_exact q11EdgeS000G009082P06AtanRatio_exact q11EdgeS000G009082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P06AtanSeries.lo = N3.frac (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4aff5f5e5697526a
  have hBridge5 : q11EdgeS000G009082P06AtanSeries.hi = N3.frac (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e01fa8d5166ce83a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) + (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Int) * 1) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Int) * 1 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P06AtanSeries.lo) = N3.frac (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) + (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Int) * 1) * (((6435 * 2 ^ 455 : Nat) : Int) : Int) = (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Int) * 1 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P06AtanSeries.hi) = N3.frac (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451) (((6435 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P06AtanShifted.lo = N3.frac (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7f0f6c74348b8f14
  have hBridge17 : q11EdgeS000G009082P06AtanShifted.hi = N3.frac (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3a1f2455bf1517ce
  have hInt18 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P06AtanSeries.lo) = q11EdgeS000G009082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) = (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P06AtanSeries.hi) = q11EdgeS000G009082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4fed0628970fe790 : q11EdgeS000G009082P06AtanPositive.lo = N3.frac (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43c5b7dd3b723240 : q11EdgeS000G009082P06AtanPositive.hi = N3.frac (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P06AtanPositive_exact : atanP q11EdgeS000G009082P06AtanMagnitude = q11EdgeS000G009082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P06AtanMagnitude q11EdgeS000G009082P06AtanReduced q11EdgeS000G009082P06AtanShifted q11EdgeS000G009082P06AtanPositive
    q11EdgeS000G009082P06AtanReduced_exact q11EdgeS000G009082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P06AtanMagnitude = N3.frac (585974554874934805963) (6952571675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6952571675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6952571674999999999 rfl
  have hInt7 : (1 : Int) * 6952571675000000000 < (585974554874934805963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579021983199934805962 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P06AtanShifted.lo = N3.frac (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7f0f6c74348b8f14
  have hBridge24 : q11EdgeS000G009082P06AtanShifted.hi = N3.frac (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451) (((6435 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3a1f2455bf1517ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) - (7103018028076036550103011962123591347503652053808529874342399231634390411826868860277073584786042844096532192790596409127029616230568885451 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) = (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193 : Int) * 100000000000000000000 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P06AtanShifted.hi) = N3.frac (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 455 : Nat) : Int) - (7103018027531537969729851489646010013664755977474035247231736149722681640803254380226001422135684733203848283110539839414436590240678216501 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) = (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751 : Int) * 200000000000000000000 * ((6435 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P06AtanShifted.lo) = N3.frac (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P06AtanPositive.lo = N3.frac (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4fed0628970fe790
  have hBridge46 : q11EdgeS000G009082P06AtanPositive.hi = N3.frac (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_43c5b7dd3b723240
  have hInt47 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) = (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P06AtanShifted.hi) = q11EdgeS000G009082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) = (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P06AtanShifted.lo) = q11EdgeS000G009082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P06AtanValue_exact : atanI q11EdgeS000G009082P06AtanArgument = q11EdgeS000G009082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P06AtanArgument q11EdgeS000G009082P06AtanMagnitude q11EdgeS000G009082P06AtanPositive q11EdgeS000G009082P06AtanValue
    q11EdgeS000G009082P06AtanMagnitude_exact q11EdgeS000G009082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P06AtanArgument = N3.frac (585974554874934805963) (6952571675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6952571675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6952571674999999999 rfl
  have hInt7 : (0 : Int) * 6952571675000000000 ≤ (585974554874934805963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585974554874934805963 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P06AtanPositive.lo = N3.frac (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4fed0628970fe790
  have hBridge10 : q11EdgeS000G009082P06AtanPositive.hi = N3.frac (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751) (((122737884521484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_43c5b7dd3b723240
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1714063763649 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) ≤ (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6062765241265272739481153876204029784929596943761331014974920964164075988779067706163108955211900074333829301757191635935349280530125938804893615829024768 rfl
  have hInt13 : (17801385612034444366905814796671269020800691788028093430344416328055752151566809108773114386660087894537501953094739972476758131300971355958775897614764193 : Int) * 1099511627776 < ((1714063763649 : Int)+1) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5356197627001891178206587099770846139303025507466431968207182140639180405287620859764721638887388364102466661466252834285097891052235661195106384170975231 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P06AtanPositive.lo) = N3.frac (1714063763649) 1099511627776 := root129_rdn_cert (1714063763649 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1714063763651 : Int)-1) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) < (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6062765304041863387577115672397546496339308934540596842519260821866330620359499831029240757967530642723442148934930755141950377934217474730581478160203775 rfl
  have hInt17 : (17801385612044829853191340558745102653305674378641276499600105942576137120715195181243905574076480719059887915255606145994329340158948980778559468921894751 : Int) * 1099511627776 ≤ (1714063763651 : Int) * ((122737884521484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5356197564225300530110625303577329427893313516687166140662842282936925773707188734898589836131757795712853814288513715078496793648144125269418521839796224 rfl
  have hBridge18 : (rup q11EdgeS000G009082P06AtanPositive.hi) = N3.frac (1714063763651) 1099511627776 := root129_rup_cert (1714063763651 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P06AtanValue.lo = N3.frac (1714063763649) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082P06AtanValue.hi = N3.frac (1714063763651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714063763649 : Int) * 1099511627776 = (1714063763649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P06AtanPositive.lo) = q11EdgeS000G009082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714063763651 : Int) * 1099511627776 = (1714063763651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P06AtanPositive.hi) = q11EdgeS000G009082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P06 : EV := ⟨⟨((-123792216385 : Rat) / 137438953472), ((-990337731077 : Rat) / 1099511627776)⟩, ⟨((749882580349 : Rat) / 2199023255552), ((749882580351 : Rat) / 2199023255552)⟩, ⟨((1714063763649 : Rat) / 1099511627776), ((1714063763651 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082P06AtU_exact : edge q11EdgeS000G009082P06U q11EdgeS000G009082Y = q11EdgeS000G009082P06 := by
  refine q11Edge082_exact q11EdgeS000G009082P06U q11EdgeS000G009082Y q11EdgeS000G009082P06LogArgument q11EdgeS000G009082P06AtanArgument q11EdgeS000G009082P06LogValue q11EdgeS000G009082P06AtanValue q11EdgeS000G009082P06
    q11EdgeS000G009082P06LogArgument_exact q11EdgeS000G009082P06AtanArgument_exact q11EdgeS000G009082P06LogValue_exact q11EdgeS000G009082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P06U = N3.frac (1757923664624804417889) (1250066367045031805000) := rfl
  have hBridge5 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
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
  have hInt17 : 0 < (1250066367045031805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250066367045031804999 rfl
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (1757923664624804417889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757923664624804417889 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P06LogValue.lo = N3.frac (749882580349) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082P06LogValue.hi = N3.frac (749882580351) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749882580349 : Int) * (2199023255552 : Int) = (749882580349 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.lo) = N3.frac (749882580349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749882580351 : Int) * (2199023255552 : Int) = (749882580351 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.hi) = N3.frac (749882580351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P06AtanValue.lo = N3.frac (1714063763649) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082P06AtanValue.hi = N3.frac (1714063763651) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749882580349 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449140675203 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449140675203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1757923664624804417889 : Int) * (-1449140675203 : Int) * (2748925012115427206018482831360000 : Int) = (-2547478686309721199801482831906467 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2547478686309721199801482831906467) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1714063763649 : Int) * (4295195331430355009403879424 : Int) = (111723292240218112894453125 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P06AtanValue.lo) = N3.frac (111723292240218112894453125) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2547478686309721199801482831906467 : Int) * 4295195331430355009403879424 + (111723292240218112894453125 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (-2475975779275981607549032831906467 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P06AtanValue.lo)) = N3.frac (-2475975779275981607549032831906467) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749882580351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449140675201 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449140675201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1757923664624804417889 : Int) * (-1449140675201 : Int) * (2748925012115427206018482831360000 : Int) = (-2547478686306205352472233223070689 : Int) * 1250066367045031805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2547478686306205352472233223070689) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1714063763651 : Int) * (4295195331430355009403879424 : Int) = (111723292240348473613359375 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P06AtanValue.hi) = N3.frac (111723292240348473613359375) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748925012115427206018482831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2547478686306205352472233223070689 : Int) * 4295195331430355009403879424 + (111723292240348473613359375 : Int) * 2748925012115427206018482831360000) * (2748925012115427206018482831360000 : Int) = (-2475975779272382329359683223070689 : Int) * 2748925012115427206018482831360000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P06AtanValue.hi)) = N3.frac (-2475975779272382329359683223070689) (2748925012115427206018482831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-990337731080 : Int) * 2748925012115427206018482831360000 ≤ (-2475975779275981607549032831906467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1769066216773709009050150117572608 rfl
  have hInt80 : (-2475975779275981607549032831906467 : Int) * 1099511627776 < ((-990337731080 : Int)+1) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979858795341718196968332713787391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P06AtanValue.lo))) = N3.frac (-990337731080) 1099511627776 := root129_rdn_cert (-990337731080 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748925012115427206018482831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-990337731077 : Int)-1) * 2748925012115427206018482831360000 < (-2475975779272382329359683223070689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228664413333296954788325502222335 rfl
  have hInt84 : (-2475975779272382329359683223070689 : Int) * 1099511627776 ≤ (-990337731077 : Int) * 2748925012115427206018482831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2520260598782130251230157329137664 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P06AtanValue.hi))) = N3.frac (-990337731077) 1099511627776 := root129_rup_cert (-990337731077 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P06.g.lo = N3.frac (-123792216385) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-990337731080 : Int) * 137438953472 = (-123792216385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P06AtanValue.lo))) = q11EdgeS000G009082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P06.g.hi = N3.frac (-990337731077) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-990337731077 : Int) * 1099511627776 = (-990337731077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P06AtanValue.hi))) = q11EdgeS000G009082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P06.l.lo = N3.frac (749882580349) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749882580349 : Int) * 2199023255552 = (749882580349 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.lo) = q11EdgeS000G009082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P06.l.hi = N3.frac (749882580351) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749882580351 : Int) * 2199023255552 = (749882580351 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P06LogValue.hi) = q11EdgeS000G009082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P06.a.lo = N3.frac (1714063763649) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714063763649 : Int) * 1099511627776 = (1714063763649 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082P06AtanValue.lo = q11EdgeS000G009082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P06.a.hi = N3.frac (1714063763651) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714063763651 : Int) * 1099511627776 = (1714063763651 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082P06AtanValue.hi = q11EdgeS000G009082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P06_exact : edge (q11EdgeS000G009082X - pinnedEdge 6) q11EdgeS000G009082Y = q11EdgeS000G009082P06 := by
  rw [q11EdgeS000G009082P06U_exact]
  exact q11EdgeS000G009082P06AtU_exact

end Li2Lean.P0.Q11Data
end
