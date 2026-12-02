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
def q11EdgeS000G009082P08U : Rat := ((1445407072863546466639 : Rat) / 1250066367045031805000)
def q11EdgeS000G009082P08LogArgument : Rat := ((2089636650560029635257582842060701539956321 : Rat) / 1562665922017164178753632733461558025000000)
def q11EdgeS000G009082P08AtanArgument : Rat := ((206486724694792352377 : Rat) / 2979673575000000000)
theorem q11EdgeS000G009082P08U_exact : q11EdgeS000G009082X - pinnedEdge 8 = q11EdgeS000G009082P08U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (40 : Int) * 1250066367045031805000) * (1250066367045031805000 : Int) = (1445407072863546466639 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 8) = N3.frac (1445407072863546466639) (1250066367045031805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P08U = N3.frac (1445407072863546466639) (1250066367045031805000) := rfl
  have hInt9 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1445407072863546466639 : Int) * 1250066367045031805000 = (1445407072863546466639 : Int) * 1250066367045031805000 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 8) = q11EdgeS000G009082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P08LogArgument_exact : q11EdgeS000G009082P08U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P08LogArgument := by
  have hBridge1 : q11EdgeS000G009082P08U = N3.frac (1445407072863546466639) (1250066367045031805000) := rfl
  have hInt2 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1445407072863546466639 : Int) * (1445407072863546466639 : Int) * (1562665922017164178753632733461558025000000 : Int) = (2089201606283965524506957842060701539956321 : Int) * 1250066367045031805000 * 1250066367045031805000 := rfl
  have hBridge6 : (q11EdgeS000G009082P08U * q11EdgeS000G009082P08U) = N3.frac (2089201606283965524506957842060701539956321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08U ^ 2) = (q11EdgeS000G009082P08U * q11EdgeS000G009082P08U) := pow_two q11EdgeS000G009082P08U
  have hBridge8 : (q11EdgeS000G009082P08U ^ 2) = N3.frac (2089201606283965524506957842060701539956321) (1562665922017164178753632733461558025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2089201606283965524506957842060701539956321 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 1562665922017164178753632733461558025000000) * (1562665922017164178753632733461558025000000 : Int) = (2089636650560029635257582842060701539956321 : Int) * 1562665922017164178753632733461558025000000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P08U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (2089636650560029635257582842060701539956321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P08LogArgument = N3.frac (2089636650560029635257582842060701539956321) (1562665922017164178753632733461558025000000) := rfl
  have hInt23 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2089636650560029635257582842060701539956321 : Int) * 1562665922017164178753632733461558025000000 = (2089636650560029635257582842060701539956321 : Int) * 1562665922017164178753632733461558025000000 := rfl
  have hBridge26 : ((q11EdgeS000G009082P08U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P08AtanArgument_exact : q11EdgeS000G009082P08U / q11EdgeS000G009082Y = q11EdgeS000G009082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P08U = N3.frac (1445407072863546466639) (1250066367045031805000) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2979673575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1445407072863546466639 : Int) * 250013273409006361 * (2979673575000000000 : Int) = (206486724694792352377 : Int) * 1250066367045031805000 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P08U / q11EdgeS000G009082Y) = N3.frac (206486724694792352377) (2979673575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P08AtanArgument = N3.frac (206486724694792352377) (2979673575000000000) := rfl
  have hInt10 : (2979673575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2979673575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206486724694792352377 : Int) * 2979673575000000000 = (206486724694792352377 : Int) * 2979673575000000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P08U / q11EdgeS000G009082Y) = q11EdgeS000G009082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P08LogK : Int := 1
def q11EdgeS000G009082P08LogDown : Rat := ((735147469061 : Rat) / 1099511627776)
def q11EdgeS000G009082P08LogUp : Rat := ((367573734531 : Rat) / 549755813888)
def q11EdgeS000G009082P08LogY : Rat := ((-364364158715 : Rat) / 1834659096837)
theorem q11EdgeS000G009082P08LogK_exact : logRed q11EdgeS000G009082P08LogArgument = q11EdgeS000G009082P08LogK := by
  have hBridge1 : q11EdgeS000G009082P08LogArgument = N3.frac (2089636650560029635257582842060701539956321) (1562665922017164178753632733461558025000000) := rfl
  have hInt2 : (1562665922017164178753632733461558025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (694746595601816231739955978766363785578081 : Int) * 2089636650560029635257582842060701539956321 + (-929032833292576659466827593192229809668499 : Int) * 1562665922017164178753632733461558025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P08LogArgument.num = (2089636650560029635257582842060701539956321 : Int) ∧ q11EdgeS000G009082P08LogArgument.den = (1562665922017164178753632733461558025000000 : Nat) := N3.canonical hInt2 (694746595601816231739955978766363785578081) (-929032833292576659466827593192229809668499) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2089636650560029635257582842060701539956321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2089636650560029635257582842060701539956321 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2089636650560029635257582842060701539956321 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562665922017164178753632733461558025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562665922017164178753632733461558025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562665922017164178753632733461558025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2089636650560029635257582842060701539956321 : Int) * 1 * (1562665922017164178753632733461558025000000 : Int) = (2089636650560029635257582842060701539956321 : Int) * 1562665922017164178753632733461558025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P08LogArgument / pow2z (0 : Int)) = N3.frac (2089636650560029635257582842060701539956321) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt41 : (4 : Int) * 1562665922017164178753632733461558025000000 < (2089636650560029635257582842060701539956321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18246263611432190758217592335872519868962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G009082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2089636650560029635257582842060701539956321 : Int) - (Nat.log2 1562665922017164178753632733461558025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G009082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G009082P08LogDown_exact : rdn (q11EdgeS000G009082P08LogArgument / pow2z q11EdgeS000G009082P08LogK) = q11EdgeS000G009082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogArgument = N3.frac (2089636650560029635257582842060701539956321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125331844034328357507265466923116050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089636650560029635257582842060701539956321 : Int) * 1 * (3125331844034328357507265466923116050000000 : Int) = (2089636650560029635257582842060701539956321 : Int) * 1562665922017164178753632733461558025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P08LogArgument / pow2z q11EdgeS000G009082P08LogK) = N3.frac (2089636650560029635257582842060701539956321) (3125331844034328357507265466923116050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125331844034328357507265466923116050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735147469061 : Int) * 3125331844034328357507265466923116050000000 ≤ (2089636650560029635257582842060701539956321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62202642377084793755093164796877600372096 rfl
  have hInt18 : (2089636650560029635257582842060701539956321 : Int) * 1099511627776 < ((735147469061 : Int)+1) * 3125331844034328357507265466923116050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3063129201657243563752172302126238449627903 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P08LogArgument / pow2z q11EdgeS000G009082P08LogK)) = N3.frac (735147469061) 1099511627776 := root129_rdn_cert (735147469061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P08LogDown = N3.frac (735147469061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735147469061 : Int) * 1099511627776 = (735147469061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P08LogArgument / pow2z q11EdgeS000G009082P08LogK)) = q11EdgeS000G009082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P08LogUp_exact : rup (q11EdgeS000G009082P08LogArgument / pow2z q11EdgeS000G009082P08LogK) = q11EdgeS000G009082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogArgument = N3.frac (2089636650560029635257582842060701539956321) (1562665922017164178753632733461558025000000) := rfl
  have hInt10 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125331844034328357507265466923116050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089636650560029635257582842060701539956321 : Int) * 1 * (3125331844034328357507265466923116050000000 : Int) = (2089636650560029635257582842060701539956321 : Int) * 1562665922017164178753632733461558025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P08LogArgument / pow2z q11EdgeS000G009082P08LogK) = N3.frac (2089636650560029635257582842060701539956321) (3125331844034328357507265466923116050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125331844034328357507265466923116050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735147469062 : Int)-1) * 3125331844034328357507265466923116050000000 < (2089636650560029635257582842060701539956321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62202642377084793755093164796877600372095 rfl
  have hInt18 : (2089636650560029635257582842060701539956321 : Int) * 1099511627776 ≤ (735147469062 : Int) * 3125331844034328357507265466923116050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3063129201657243563752172302126238449627904 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P08LogArgument / pow2z q11EdgeS000G009082P08LogK)) = N3.frac (735147469062) 1099511627776 := root129_rup_cert (735147469062 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P08LogUp = N3.frac (367573734531) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735147469062 : Int) * 549755813888 = (367573734531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P08LogArgument / pow2z q11EdgeS000G009082P08LogK)) = q11EdgeS000G009082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P08LogY_exact : logCoordinate q11EdgeS000G009082P08LogDown = q11EdgeS000G009082P08LogY := by
  have hBridge1 : q11EdgeS000G009082P08LogDown = N3.frac (735147469061) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735147469061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364364158715 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P08LogDown - (1 : Rat)) = N3.frac (-364364158715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735147469061 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834659096837 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P08LogDown + (1 : Rat)) = N3.frac (1834659096837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364364158715 : Int) * 1099511627776 * (1834659096837 : Int) = (-364364158715 : Int) * 1099511627776 * (1834659096837 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P08LogDown - (1 : Rat)) / (q11EdgeS000G009082P08LogDown + (1 : Rat))) = N3.frac (-364364158715) (1834659096837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P08LogDown = ((q11EdgeS000G009082P08LogDown - (1 : Rat)) / (q11EdgeS000G009082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P08LogDown = N3.frac (-364364158715) (1834659096837) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt23 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364364158715 : Int) * 1834659096837 = (-364364158715 : Int) * 1834659096837 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P08LogDown = q11EdgeS000G009082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P08LogH0 : Rat := ((1605591533242178621285164014440548587010859257273225460421633558755000035507466559215011038330647535090315957814261292157388 : Rat) / 1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113)
def q11EdgeS000G009082P08LogH1 : Rat := ((160709999656344889666358624178519537046241561971133254463173069760673384919018669176631783778767219 : Rat) / 470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777)
def q11EdgeS000G009082P08LogH2 : Rat := ((143895283956033970380080963814595084542570310353296442795893068532334461408 : Rat) / 699155384049298542123113133599043357789250361633686457872065398197665120165)
def q11EdgeS000G009082P08LogH3 : Rat := ((6122580869832042212812825853853180925842021859051 : Rat) / 41542530258139538838616882887346461624463236944457)
def q11EdgeS000G009082P08LogH4 : Rat := ((1415576488114041828574492 : Rat) / 12341904672558107325816753)
def q11EdgeS000G009082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P08LogP1 : Rat := ((132761240156089710451225 : Rat) / 3365974001606756543404569)
def q11EdgeS000G009082P08LogP2 : Rat := ((17625546887782927045855178746747258993104000625 : Rat) / 11329780979492601501440968060185398624853610075761)
def q11EdgeS000G009082P08LogP3 : Rat := ((2339989463251368755695797410818354879369584701465302396559421432015625 : Rat) / 38135748220870829570351625469038728606686383361837443156658112628963552009)
def q11EdgeS000G009082P08LogP4 : Rat := ((310659903093434425481254678784250941407380545745959002457897006056916237353628557380000390625 : Rat) / 128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121)
def q11EdgeS000G009082P08LogP5 : Rat := ((41243594001455004508238765061919449337767210851038894437147215436166492016558921318031081228913041576333645009765625 : Rat) / 432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849)
def q11EdgeS000G009082P08LogP6 : Rat := ((5475550688127428848374360600735318732702329399481758430386290331527551553708966463010463289107307763581664267600445182473412543750244140625 : Rat) / 1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081)
theorem q11EdgeS000G009082P08LogH6_exact : hsum (q11EdgeS000G009082P08LogY ^ 2) 6 0 = q11EdgeS000G009082P08LogH6 := by
  have hBridge1 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt2 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge6 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge8 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P08LogH5_exact : hsum (q11EdgeS000G009082P08LogY ^ 2) 5 1 = q11EdgeS000G009082P08LogH5 := by
  have hBridge1 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt2 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge6 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge8 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132761240156089710451225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365974001606756543404569 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH6)) = q11EdgeS000G009082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 5 0 q11EdgeS000G009082P08LogH6 q11EdgeS000G009082P08LogH5 q11EdgeS000G009082P08LogH6_exact hBridge32
theorem q11EdgeS000G009082P08LogH4_exact : hsum (q11EdgeS000G009082P08LogY ^ 2) 4 2 = q11EdgeS000G009082P08LogH4 := by
  have hBridge1 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt2 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge6 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge8 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogH4 = N3.frac (1415576488114041828574492) (12341904672558107325816753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37025714017674321977450259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132761240156089710451225 : Int) * (1 : Int) * (37025714017674321977450259 : Int) = (132761240156089710451225 : Int) * 3365974001606756543404569 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH5) = N3.frac (132761240156089710451225) (37025714017674321977450259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37025714017674321977450259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12341904672558107325816753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37025714017674321977450259 + (132761240156089710451225 : Int) * 9) * (12341904672558107325816753 : Int) = (1415576488114041828574492 : Int) * 9 * 37025714017674321977450259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH5)) = N3.frac (1415576488114041828574492) (12341904672558107325816753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12341904672558107325816753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12341904672558107325816753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1415576488114041828574492 : Int) * 12341904672558107325816753 = (1415576488114041828574492 : Int) * 12341904672558107325816753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH5)) = q11EdgeS000G009082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 4 1 q11EdgeS000G009082P08LogH5 q11EdgeS000G009082P08LogH4 q11EdgeS000G009082P08LogH5_exact hBridge32
theorem q11EdgeS000G009082P08LogH3_exact : hsum (q11EdgeS000G009082P08LogY ^ 2) 3 3 = q11EdgeS000G009082P08LogH3 := by
  have hBridge1 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt2 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge6 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge8 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogH3 = N3.frac (6122580869832042212812825853853180925842021859051) (41542530258139538838616882887346461624463236944457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P08LogH4 = N3.frac (1415576488114041828574492) (12341904672558107325816753) := rfl
  have hInt19 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12341904672558107325816753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41542530258139538838616882887346461624463236944457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132761240156089710451225 : Int) * (1415576488114041828574492 : Int) * (41542530258139538838616882887346461624463236944457 : Int) = (187933690097822378724699727089400693775845152700 : Int) * 3365974001606756543404569 * 12341904672558107325816753 := rfl
  have hBridge23 : ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH4) = N3.frac (187933690097822378724699727089400693775845152700) (41542530258139538838616882887346461624463236944457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41542530258139538838616882887346461624463236944457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41542530258139538838616882887346461624463236944457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41542530258139538838616882887346461624463236944457 + (187933690097822378724699727089400693775845152700 : Int) * 7) * (41542530258139538838616882887346461624463236944457 : Int) = (6122580869832042212812825853853180925842021859051 : Int) * 7 * 41542530258139538838616882887346461624463236944457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH4)) = N3.frac (6122580869832042212812825853853180925842021859051) (41542530258139538838616882887346461624463236944457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41542530258139538838616882887346461624463236944457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41542530258139538838616882887346461624463236944457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6122580869832042212812825853853180925842021859051 : Int) * 41542530258139538838616882887346461624463236944457 = (6122580869832042212812825853853180925842021859051 : Int) * 41542530258139538838616882887346461624463236944457 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH4)) = q11EdgeS000G009082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 3 2 q11EdgeS000G009082P08LogH4 q11EdgeS000G009082P08LogH3 q11EdgeS000G009082P08LogH4_exact hBridge32
theorem q11EdgeS000G009082P08LogH2_exact : hsum (q11EdgeS000G009082P08LogY ^ 2) 2 4 = q11EdgeS000G009082P08LogH2 := by
  have hBridge1 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt2 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge6 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge8 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogH2 = N3.frac (143895283956033970380080963814595084542570310353296442795893068532334461408) (699155384049298542123113133599043357789250361633686457872065398197665120165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P08LogH3 = N3.frac (6122580869832042212812825853853180925842021859051) (41542530258139538838616882887346461624463236944457) := rfl
  have hInt19 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41542530258139538838616882887346461624463236944457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139831076809859708424622626719808671557850072326737291574413079639533024033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132761240156089710451225 : Int) * (6122580869832042212812825853853180925842021859051 : Int) * (139831076809859708424622626719808671557850072326737291574413079639533024033 : Int) = (812841429234852391091667418957282596944047605311830244295997778560287475 : Int) * 3365974001606756543404569 * 41542530258139538838616882887346461624463236944457 := rfl
  have hBridge23 : ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH3) = N3.frac (812841429234852391091667418957282596944047605311830244295997778560287475) (139831076809859708424622626719808671557850072326737291574413079639533024033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139831076809859708424622626719808671557850072326737291574413079639533024033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (699155384049298542123113133599043357789250361633686457872065398197665120165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139831076809859708424622626719808671557850072326737291574413079639533024033 + (812841429234852391091667418957282596944047605311830244295997778560287475 : Int) * 5) * (699155384049298542123113133599043357789250361633686457872065398197665120165 : Int) = (143895283956033970380080963814595084542570310353296442795893068532334461408 : Int) * 5 * 139831076809859708424622626719808671557850072326737291574413079639533024033 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH3)) = N3.frac (143895283956033970380080963814595084542570310353296442795893068532334461408) (699155384049298542123113133599043357789250361633686457872065398197665120165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (699155384049298542123113133599043357789250361633686457872065398197665120165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (699155384049298542123113133599043357789250361633686457872065398197665120165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143895283956033970380080963814595084542570310353296442795893068532334461408 : Int) * 699155384049298542123113133599043357789250361633686457872065398197665120165 = (143895283956033970380080963814595084542570310353296442795893068532334461408 : Int) * 699155384049298542123113133599043357789250361633686457872065398197665120165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH3)) = q11EdgeS000G009082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 2 3 q11EdgeS000G009082P08LogH3 q11EdgeS000G009082P08LogH2 q11EdgeS000G009082P08LogH3_exact hBridge32
theorem q11EdgeS000G009082P08LogH1_exact : hsum (q11EdgeS000G009082P08LogY ^ 2) 1 5 = q11EdgeS000G009082P08LogH1 := by
  have hBridge1 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt2 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge6 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge8 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogH1 = N3.frac (160709999656344889666358624178519537046241561971133254463173069760673384919018669176631783778767219) (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P08LogH2 = N3.frac (143895283956033970380080963814595084542570310353296442795893068532334461408) (699155384049298542123113133599043357789250361633686457872065398197665120165) := rfl
  have hInt19 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (699155384049298542123113133599043357789250361633686457872065398197665120165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132761240156089710451225 : Int) * (143895283956033970380080963814595084542570310353296442795893068532334461408 : Int) * (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 : Int) = (3820743270123149719555392949251525844973828120120884650709831654993285770011457494536705805764960 : Int) * 3365974001606756543404569 * 699155384049298542123113133599043357789250361633686457872065398197665120165 := rfl
  have hBridge23 : ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH2) = N3.frac (3820743270123149719555392949251525844973828120120884650709831654993285770011457494536705805764960) (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 + (3820743270123149719555392949251525844973828120120884650709831654993285770011457494536705805764960 : Int) * 3) * (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 : Int) = (160709999656344889666358624178519537046241561971133254463173069760673384919018669176631783778767219 : Int) * 3 * 470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH2)) = N3.frac (160709999656344889666358624178519537046241561971133254463173069760673384919018669176631783778767219) (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160709999656344889666358624178519537046241561971133254463173069760673384919018669176631783778767219 : Int) * 470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 = (160709999656344889666358624178519537046241561971133254463173069760673384919018669176631783778767219 : Int) * 470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH2)) = q11EdgeS000G009082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 1 4 q11EdgeS000G009082P08LogH2 q11EdgeS000G009082P08LogH1 q11EdgeS000G009082P08LogH2_exact hBridge32
theorem q11EdgeS000G009082P08LogH0_exact : hsum (q11EdgeS000G009082P08LogY ^ 2) 0 6 = q11EdgeS000G009082P08LogH0 := by
  have hBridge1 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt2 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge6 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge8 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P08LogH0 = N3.frac (1605591533242178621285164014440548587010859257273225460421633558755000035507466559215011038330647535090315957814261292157388) (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P08LogH1 = N3.frac (160709999656344889666358624178519537046241561971133254463173069760673384919018669176631783778767219) (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777) := rfl
  have hInt19 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132761240156089710451225 : Int) * (160709999656344889666358624178519537046241561971133254463173069760673384919018669176631783778767219 : Int) * (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 : Int) = (21336058859861098732744300313572372346211740068659075169477957936970994700744764562527260304331614571827716006790728393275 : Int) * 3365974001606756543404569 * 470667769158665219840409693687804033603803201553037109437389714317040297447021635046285233919006777 := rfl
  have hBridge23 : ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH1) = N3.frac (21336058859861098732744300313572372346211740068659075169477957936970994700744764562527260304331614571827716006790728393275) (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 + (21336058859861098732744300313572372346211740068659075169477957936970994700744764562527260304331614571827716006790728393275 : Int) * 1) * (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 : Int) = (1605591533242178621285164014440548587010859257273225460421633558755000035507466559215011038330647535090315957814261292157388 : Int) * 1 * 1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH1)) = N3.frac (1605591533242178621285164014440548587010859257273225460421633558755000035507466559215011038330647535090315957814261292157388) (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1605591533242178621285164014440548587010859257273225460421633558755000035507466559215011038330647535090315957814261292157388 : Int) * 1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 = (1605591533242178621285164014440548587010859257273225460421633558755000035507466559215011038330647535090315957814261292157388 : Int) * 1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P08LogY ^ 2) * q11EdgeS000G009082P08LogH1)) = q11EdgeS000G009082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 0 5 q11EdgeS000G009082P08LogH1 q11EdgeS000G009082P08LogH0 q11EdgeS000G009082P08LogH1_exact hBridge32
theorem q11EdgeS000G009082P08LogP0_exact : (q11EdgeS000G009082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P08LogP0 := by
  have hBridge1 : q11EdgeS000G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P08LogP1_exact : (q11EdgeS000G009082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P08LogP1 := by
  have hBridge1 : q11EdgeS000G009082P08LogP1 = N3.frac (132761240156089710451225) (3365974001606756543404569) := rfl
  have hBridge2 : q11EdgeS000G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt4 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge8 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge10 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132761240156089710451225 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1 * 3365974001606756543404569 := rfl
  have hBridge15 : (q11EdgeS000G009082P08LogP0 * (q11EdgeS000G009082P08LogY ^ 2)) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132761240156089710451225 : Int) * 3365974001606756543404569 = (132761240156089710451225 : Int) * 3365974001606756543404569 := rfl
  have hBridge19 : (q11EdgeS000G009082P08LogP0 * (q11EdgeS000G009082P08LogY ^ 2)) = q11EdgeS000G009082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 0 q11EdgeS000G009082P08LogP0 q11EdgeS000G009082P08LogP1 q11EdgeS000G009082P08LogP0_exact hBridge19
theorem q11EdgeS000G009082P08LogP2_exact : (q11EdgeS000G009082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P08LogP2 := by
  have hBridge1 : q11EdgeS000G009082P08LogP2 = N3.frac (17625546887782927045855178746747258993104000625) (11329780979492601501440968060185398624853610075761) := rfl
  have hBridge2 : q11EdgeS000G009082P08LogP1 = N3.frac (132761240156089710451225) (3365974001606756543404569) := rfl
  have hBridge3 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt4 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge8 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge10 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge9.trans hBridge8
  have hInt11 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11329780979492601501440968060185398624853610075761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132761240156089710451225 : Int) * (132761240156089710451225 : Int) * (11329780979492601501440968060185398624853610075761 : Int) = (17625546887782927045855178746747258993104000625 : Int) * 3365974001606756543404569 * 3365974001606756543404569 := rfl
  have hBridge15 : (q11EdgeS000G009082P08LogP1 * (q11EdgeS000G009082P08LogY ^ 2)) = N3.frac (17625546887782927045855178746747258993104000625) (11329780979492601501440968060185398624853610075761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11329780979492601501440968060185398624853610075761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11329780979492601501440968060185398624853610075761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17625546887782927045855178746747258993104000625 : Int) * 11329780979492601501440968060185398624853610075761 = (17625546887782927045855178746747258993104000625 : Int) * 11329780979492601501440968060185398624853610075761 := rfl
  have hBridge19 : (q11EdgeS000G009082P08LogP1 * (q11EdgeS000G009082P08LogY ^ 2)) = q11EdgeS000G009082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 1 q11EdgeS000G009082P08LogP1 q11EdgeS000G009082P08LogP2 q11EdgeS000G009082P08LogP1_exact hBridge19
theorem q11EdgeS000G009082P08LogP3_exact : (q11EdgeS000G009082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P08LogP3 := by
  have hBridge1 : q11EdgeS000G009082P08LogP3 = N3.frac (2339989463251368755695797410818354879369584701465302396559421432015625) (38135748220870829570351625469038728606686383361837443156658112628963552009) := rfl
  have hBridge2 : q11EdgeS000G009082P08LogP2 = N3.frac (17625546887782927045855178746747258993104000625) (11329780979492601501440968060185398624853610075761) := rfl
  have hBridge3 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt4 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge8 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge10 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge9.trans hBridge8
  have hInt11 : (11329780979492601501440968060185398624853610075761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38135748220870829570351625469038728606686383361837443156658112628963552009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17625546887782927045855178746747258993104000625 : Int) * (132761240156089710451225 : Int) * (38135748220870829570351625469038728606686383361837443156658112628963552009 : Int) = (2339989463251368755695797410818354879369584701465302396559421432015625 : Int) * 11329780979492601501440968060185398624853610075761 * 3365974001606756543404569 := rfl
  have hBridge15 : (q11EdgeS000G009082P08LogP2 * (q11EdgeS000G009082P08LogY ^ 2)) = N3.frac (2339989463251368755695797410818354879369584701465302396559421432015625) (38135748220870829570351625469038728606686383361837443156658112628963552009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38135748220870829570351625469038728606686383361837443156658112628963552009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38135748220870829570351625469038728606686383361837443156658112628963552009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2339989463251368755695797410818354879369584701465302396559421432015625 : Int) * 38135748220870829570351625469038728606686383361837443156658112628963552009 = (2339989463251368755695797410818354879369584701465302396559421432015625 : Int) * 38135748220870829570351625469038728606686383361837443156658112628963552009 := rfl
  have hBridge19 : (q11EdgeS000G009082P08LogP2 * (q11EdgeS000G009082P08LogY ^ 2)) = q11EdgeS000G009082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 2 q11EdgeS000G009082P08LogP2 q11EdgeS000G009082P08LogP3 q11EdgeS000G009082P08LogP2_exact hBridge19
theorem q11EdgeS000G009082P08LogP4_exact : (q11EdgeS000G009082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P08LogP4 := by
  have hBridge1 : q11EdgeS000G009082P08LogP4 = N3.frac (310659903093434425481254678784250941407380545745959002457897006056916237353628557380000390625) (128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121) := rfl
  have hBridge2 : q11EdgeS000G009082P08LogP3 = N3.frac (2339989463251368755695797410818354879369584701465302396559421432015625) (38135748220870829570351625469038728606686383361837443156658112628963552009) := rfl
  have hBridge3 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt4 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge8 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge10 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge9.trans hBridge8
  have hInt11 : (38135748220870829570351625469038728606686383361837443156658112628963552009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2339989463251368755695797410818354879369584701465302396559421432015625 : Int) * (132761240156089710451225 : Int) * (128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121 : Int) = (310659903093434425481254678784250941407380545745959002457897006056916237353628557380000390625 : Int) * 38135748220870829570351625469038728606686383361837443156658112628963552009 * 3365974001606756543404569 := rfl
  have hBridge15 : (q11EdgeS000G009082P08LogP3 * (q11EdgeS000G009082P08LogY ^ 2)) = N3.frac (310659903093434425481254678784250941407380545745959002457897006056916237353628557380000390625) (128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310659903093434425481254678784250941407380545745959002457897006056916237353628557380000390625 : Int) * 128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121 = (310659903093434425481254678784250941407380545745959002457897006056916237353628557380000390625 : Int) * 128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121 := rfl
  have hBridge19 : (q11EdgeS000G009082P08LogP3 * (q11EdgeS000G009082P08LogY ^ 2)) = q11EdgeS000G009082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 3 q11EdgeS000G009082P08LogP3 q11EdgeS000G009082P08LogP4 q11EdgeS000G009082P08LogP3_exact hBridge19
theorem q11EdgeS000G009082P08LogP5_exact : (q11EdgeS000G009082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P08LogP5 := by
  have hBridge1 : q11EdgeS000G009082P08LogP5 = N3.frac (41243594001455004508238765061919449337767210851038894437147215436166492016558921318031081228913041576333645009765625) (432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849) := rfl
  have hBridge2 : q11EdgeS000G009082P08LogP4 = N3.frac (310659903093434425481254678784250941407380545745959002457897006056916237353628557380000390625) (128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121) := rfl
  have hBridge3 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt4 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge8 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge10 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge9.trans hBridge8
  have hInt11 : (128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310659903093434425481254678784250941407380545745959002457897006056916237353628557380000390625 : Int) * (132761240156089710451225 : Int) * (432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849 : Int) = (41243594001455004508238765061919449337767210851038894437147215436166492016558921318031081228913041576333645009765625 : Int) * 128363937043272332683748098278492009164673600423555575301106285722829172031005900467168700159729121 * 3365974001606756543404569 := rfl
  have hBridge15 : (q11EdgeS000G009082P08LogP4 * (q11EdgeS000G009082P08LogY ^ 2)) = N3.frac (41243594001455004508238765061919449337767210851038894437147215436166492016558921318031081228913041576333645009765625) (432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41243594001455004508238765061919449337767210851038894437147215436166492016558921318031081228913041576333645009765625 : Int) * 432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849 = (41243594001455004508238765061919449337767210851038894437147215436166492016558921318031081228913041576333645009765625 : Int) * 432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849 := rfl
  have hBridge19 : (q11EdgeS000G009082P08LogP4 * (q11EdgeS000G009082P08LogY ^ 2)) = q11EdgeS000G009082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 4 q11EdgeS000G009082P08LogP4 q11EdgeS000G009082P08LogP5 q11EdgeS000G009082P08LogP4_exact hBridge19
theorem q11EdgeS000G009082P08LogP6_exact : (q11EdgeS000G009082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P08LogP6 := by
  have hBridge1 : q11EdgeS000G009082P08LogP6 = N3.frac (5475550688127428848374360600735318732702329399481758430386290331527551553708966463010463289107307763581664267600445182473412543750244140625) (1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081) := rfl
  have hBridge2 : q11EdgeS000G009082P08LogP5 = N3.frac (41243594001455004508238765061919449337767210851038894437147215436166492016558921318031081228913041576333645009765625) (432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849) := rfl
  have hBridge3 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hInt4 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge8 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge10 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge9.trans hBridge8
  have hInt11 : (432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41243594001455004508238765061919449337767210851038894437147215436166492016558921318031081228913041576333645009765625 : Int) * (132761240156089710451225 : Int) * (1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081 : Int) = (5475550688127428848374360600735318732702329399481758430386290331527551553708966463010463289107307763581664267600445182473412543750244140625 : Int) * 432069674831541142514296285670993513090358413783063559614224254768553374765469580359768303098086160141405884129310153753849 * 3365974001606756543404569 := rfl
  have hBridge15 : (q11EdgeS000G009082P08LogP5 * (q11EdgeS000G009082P08LogY ^ 2)) = N3.frac (5475550688127428848374360600735318732702329399481758430386290331527551553708966463010463289107307763581664267600445182473412543750244140625) (1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5475550688127428848374360600735318732702329399481758430386290331527551553708966463010463289107307763581664267600445182473412543750244140625 : Int) * 1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081 = (5475550688127428848374360600735318732702329399481758430386290331527551553708966463010463289107307763581664267600445182473412543750244140625 : Int) * 1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081 := rfl
  have hBridge19 : (q11EdgeS000G009082P08LogP5 * (q11EdgeS000G009082P08LogY ^ 2)) = q11EdgeS000G009082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08LogY ^ 2) 5 q11EdgeS000G009082P08LogP5 q11EdgeS000G009082P08LogP6 q11EdgeS000G009082P08LogP5_exact hBridge19
def q11EdgeS000G009082P08LogPositive : QI := ⟨((159757341285 : Rat) / 549755813888), ((79878671499 : Rat) / 274877906944)⟩
theorem q11EdgeS000G009082P08LogPositive_exact : logPos q11EdgeS000G009082P08LogArgument q11EdgeS000G009082P08LogK = q11EdgeS000G009082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P08LogArgument q11EdgeS000G009082P08LogK q11EdgeS000G009082P08LogDown q11EdgeS000G009082P08LogUp q11EdgeS000G009082P08LogY q11EdgeS000G009082P08LogH0 q11EdgeS000G009082P08LogP6 q11EdgeS000G009082P08LogPositive
    q11EdgeS000G009082P08LogDown_exact q11EdgeS000G009082P08LogUp_exact q11EdgeS000G009082P08LogY_exact q11EdgeS000G009082P08LogH0_exact q11EdgeS000G009082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P08LogDown = N3.frac (735147469061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P08LogUp = N3.frac (367573734531) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G009082P08LogY = N3.frac (-364364158715) (1834659096837) := rfl
  have hBridge7 : q11EdgeS000G009082P08LogH0 = N3.frac (1605591533242178621285164014440548587010859257273225460421633558755000035507466559215011038330647535090315957814261292157388) (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113) := rfl
  have hBridge8 : q11EdgeS000G009082P08LogP6 = N3.frac (5475550688127428848374360600735318732702329399481758430386290331527551553708966463010463289107307763581664267600445182473412543750244140625) (1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735147469061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735147469060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834659096837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834659096836 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364364158715 : Int) * 1 < (0 : Int) * 1834659096837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364364158714 rfl
  have hBridge16 : q11EdgeS000G009082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G009082P08LogY) = N3.frac (364364158715) (1834659096837) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364364158715) (1834659096837))
  have hInt18 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364364158715 : Int) * (1605591533242178621285164014440548587010859257273225460421633558755000035507466559215011038330647535090315957814261292157388 : Int) * (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 : Int) = (-585020008249713369698327378232422597289293709845628539781047040821777110737473180949373227780785007124371415512532745946115505991836420 : Int) * 1834659096837 * 1584255474382317522552419714126976214664647517204566385252155600818029040806721794652483778026315920518488241807470563764113 := rfl
  have hBridge22 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0) = N3.frac (-585020008249713369698327378232422597289293709845628539781047040821777110737473180949373227780785007124371415512532745946115505991836420) (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-585020008249713369698327378232422597289293709845628539781047040821777110737473180949373227780785007124371415512532745946115505991836420 : Int) * (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 : Int) = (-1170040016499426739396654756464845194578587419691257079562094081643554221474946361898746455561570014248742831025065491892231011983672840 : Int) * 1 * 2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) = N3.frac (-1170040016499426739396654756464845194578587419691257079562094081643554221474946361898746455561570014248742831025065491892231011983672840) (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2668209473989742618938355475406187905760250364902817785885219446503285508820001235806817296182763358302495082974188088028374818444646242357716576033259365275797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364364158715 : Int) * (5475550688127428848374360600735318732702329399481758430386290331527551553708966463010463289107307763581664267600445182473412543750244140625 : Int) * (2668209473989742618938355475406187905760250364902817785885219446503285508820001235806817296182763358302495082974188088028374818444646242357716576033259365275797 : Int) = (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875 : Int) * 1834659096837 * 1454335292365652642875679075650599515759138377941151288167420841821152295541065883358498963238290742419236740627309944737175518682643771778047936081 := rfl
  have hBridge32 : ((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) = N3.frac (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875) (2668209473989742618938355475406187905760250364902817785885219446503285508820001235806817296182763358302495082974188088028374818444646242357716576033259365275797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834659096837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364364158715 : Int) * (-364364158715 : Int) * (3365974001606756543404569 : Int) = (132761240156089710451225 : Int) * 1834659096837 * 1834659096837 := rfl
  have hBridge37 : (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) = N3.frac (132761240156089710451225) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G009082P08LogY ^ 2) = (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogY) := pow_two q11EdgeS000G009082P08LogY
  have hBridge39 : (q11EdgeS000G009082P08LogY ^ 2) = N3.frac (132761240156089710451225) (3365974001606756543404569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365974001606756543404569 - (132761240156089710451225 : Int) * 1) * (3365974001606756543404569 : Int) = (3233212761450666832953344 : Int) * 1 * 3365974001606756543404569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2)) = N3.frac (3233212761450666832953344) (3365974001606756543404569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2668209473989742618938355475406187905760250364902817785885219446503285508820001235806817296182763358302495082974188088028374818444646242357716576033259365275797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365974001606756543404569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2562969564651758692552332122964685727518525472895873372493221328518540972452569624585885524950780005495171928478672117071733316087337623922824077110251326799872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3233212761450666832953344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875 : Int) * 3365974001606756543404569 * (2562969564651758692552332122964685727518525472895873372493221328518540972452569624585885524950780005495171928478672117071733316087337623922824077110251326799872 : Int) = (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875 : Int) * 2668209473989742618938355475406187905760250364902817785885219446503285508820001235806817296182763358302495082974188088028374818444646242357716576033259365275797 * (3233212761450666832953344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))) = N3.frac (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875) (2562969564651758692552332122964685727518525472895873372493221328518540972452569624585885524950780005495171928478672117071733316087337623922824077110251326799872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2562969564651758692552332122964685727518525472895873372493221328518540972452569624585885524950780005495171928478672117071733316087337623922824077110251326799872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875 : Int) * (1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936 : Int) = (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875 : Int) * 1 * 2562969564651758692552332122964685727518525472895873372493221328518540972452569624585885524950780005495171928478672117071733316087337623922824077110251326799872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2)))) = N3.frac (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875) (1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G009082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G009082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G009082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G009082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367573734531 : Int) * 1099511627776 - (735147469061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G009082P08LogUp - q11EdgeS000G009082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735147469061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735147469061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735147469061 : Int) = (1 : Int) * 1099511627776 * (735147469061 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G009082P08LogUp - q11EdgeS000G009082P08LogDown) / q11EdgeS000G009082P08LogDown) = N3.frac (1) (735147469061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1170040016499426739396654756464845194578587419691257079562094081643554221474946361898746455561570014248742831025065491892231011983672840 : Int) * 1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936 - (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875 : Int) * 2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581) * (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) = (-5674482491076881587289330372488038462699817521800424333421898193993872318164290050016972080761271486759457027510343858529092859430258500679225505745257292231065 : Int) * 2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 * 1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) = N3.frac (-5674482491076881587289330372488038462699817521800424333421898193993872318164290050016972080761271486759457027510343858529092859430258500679225505745257292231065) (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G009082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5674482491076881587289330372488038462699817521800424333421898193993872318164290050016972080761271486759457027510343858529092859430258500679225505745257292231065 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296) * (6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 : Int) = (1953292231902771923063742227445350782159740073754613992087284460828396652459406840994329724758794076571141231493568252485123473154683241830578929877427967899295168698797279891 : Int) * 14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) + ((q11EdgeS000G009082P08LogK : Rat) * L2.lo)) = N3.frac (1953292231902771923063742227445350782159740073754613992087284460828396652459406840994329724758794076571141231493568252485123473154683241830578929877427967899295168698797279891) (6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1170040016499426739396654756464845194578587419691257079562094081643554221474946361898746455561570014248742831025065491892231011983672840 : Int) * 1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936 + (1995094419980889951053945195662966420428464210162982067476559569116774762710958703246956622577976016636021216063812840671399624358685837374686279296875 : Int) * 2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581) * (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) = (-5674482447184804347709751449301244158114556272374211709836292709509561797595245270375880609328225790043984661517877105125210364659466764788137083502159147699815 : Int) * 2906568717789335656368981731709151911934423248747484183338929591104196258392897625655849664472554353156883914475098008954930775692410581 * 1281484782325879346276166061482342863759262736447936686246610664259270486226284812292942762475390002747585964239336058535866658043668811961412038555125663399936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) = N3.frac (-5674482447184804347709751449301244158114556272374211709836292709509561797595245270375880609328225790043984661517877105125210364659466764788137083502159147699815) (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735147469061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5674482447184804347709751449301244158114556272374211709836292709509561797595245270375880609328225790043984661517877105125210364659466764788137083502159147699815 : Int) * 735147469061 + (1 : Int) * 14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296) * (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) = (-5674482447165629511096915327606516779201513450774486827993104202583914994634698696872142147907372657459021291477980143942584049976807729417319319353731332312679 : Int) * 14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 * 735147469061 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) + ((q11EdgeS000G009082P08LogUp - q11EdgeS000G009082P08LogDown) / q11EdgeS000G009082P08LogDown)) = N3.frac (-5674482447165629511096915327606516779201513450774486827993104202583914994634698696872142147907372657459021291477980143942584049976807729417319319353731332312679) (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G009082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5674482447165629511096915327606516779201513450774486827993104202583914994634698696872142147907372657459021291477980143942584049976807729417319319353731332312679 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296) * (6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 : Int) = (1953292252841288576223127611760415382297136837414207229454030353119887506283213637283622016496535528900613824047466589189726789967238301218644611158520762722923371339381454189 : Int) * 14096332605584672809037826676305771501351890100927303548712717306851975348489132935222370387229290030223445606632696643894533238480356931575532424106382297399296 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) + ((q11EdgeS000G009082P08LogUp - q11EdgeS000G009082P08LogDown) / q11EdgeS000G009082P08LogDown)) + ((q11EdgeS000G009082P08LogK : Rat) * L2.hi)) = N3.frac (1953292252841288576223127611760415382297136837414207229454030353119887506283213637283622016496535528900613824047466589189726789967238301218644611158520762722923371339381454189) (6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319514682570 : Int) * 6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 ≤ (1953292231902771923063742227445350782159740073754613992087284460828396652459406840994329724758794076571141231493568252485123473154683241830578929877427967899295168698797279891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4717064441293845617563406741331554185349631685477605618556559412557962507754767067593991944144117161209873012595264091224685095897438368045462126970882819107121066394481852416 rfl
  have hInt115 : (1953292231902771923063742227445350782159740073754613992087284460828396652459406840994329724758794076571141231493568252485123473154683241830578929877427967899295168698797279891 : Int) * 1099511627776 < ((319514682570 : Int)+1) * 6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2004590739439202253567453909830484379977006584389005646965785799831018047059158167783496376792700976065558432828194315173388691067148334098937718203135228892878933605518147583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) + ((q11EdgeS000G009082P08LogK : Rat) * L2.lo))) = N3.frac (319514682570) 1099511627776 := root129_rdn_cert (319514682570 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319514685996 : Int)-1) * 6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 < (1953292252841288576223127611760415382297136837414207229454030353119887506283213637283622016496535528900613824047466589189726789967238301218644611158520762722923371339381454189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5190598960764324074325693847013136804127280567486345130102886341929446759032240187310072680150714291372749641747542718763005963584431216852744254591700330677008028333363953663 rfl
  have hInt119 : (1953292252841288576223127611760415382297136837414207229454030353119887506283213637283622016496535528900613824047466589189726789967238301218644611158520762722923371339381454189 : Int) * 1099511627776 ≤ (319514685996 : Int) * 6721655180733047871130860651162038565326638269866611265522345212388980554813925235377488320936818137275431445423458406398073786964586702144399845174018048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1531056219968723796805166804148901761199357702380266135419458870459533795781685048067415640786103845902681803675915687635067823380155485291655590582317717322991971666636046336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) + ((q11EdgeS000G009082P08LogUp - q11EdgeS000G009082P08LogDown) / q11EdgeS000G009082P08LogDown)) + ((q11EdgeS000G009082P08LogK : Rat) * L2.hi))) = N3.frac (319514685996) 1099511627776 := root129_rup_cert (319514685996 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G009082P08LogPositive.lo = N3.frac (159757341285) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G009082P08LogPositive.hi = N3.frac (79878671499) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319514682570 : Int) * 549755813888 = (159757341285 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) + ((q11EdgeS000G009082P08LogK : Rat) * L2.lo))) = q11EdgeS000G009082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319514685996 : Int) * 274877906944 = (79878671499 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G009082P08LogY * q11EdgeS000G009082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G009082P08LogY) * q11EdgeS000G009082P08LogP6) / ((1 : Rat) - (q11EdgeS000G009082P08LogY ^ 2))))) + ((q11EdgeS000G009082P08LogUp - q11EdgeS000G009082P08LogDown) / q11EdgeS000G009082P08LogDown)) + ((q11EdgeS000G009082P08LogK : Rat) * L2.hi))) = q11EdgeS000G009082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G009082P08LogValue : QI := ⟨((159757341285 : Rat) / 549755813888), ((79878671499 : Rat) / 274877906944)⟩
theorem q11EdgeS000G009082P08LogValue_exact : logI q11EdgeS000G009082P08LogArgument = q11EdgeS000G009082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P08LogArgument q11EdgeS000G009082P08LogK q11EdgeS000G009082P08LogPositive q11EdgeS000G009082P08LogValue q11EdgeS000G009082P08LogK_exact q11EdgeS000G009082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P08LogArgument = N3.frac (2089636650560029635257582842060701539956321) (1562665922017164178753632733461558025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt7 : (0 : Int) * 1562665922017164178753632733461558025000000 < (2089636650560029635257582842060701539956321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089636650560029635257582842060701539956320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P08LogPositive.lo = N3.frac (159757341285) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G009082P08LogPositive.hi = N3.frac (79878671499) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G009082P08LogValue.lo = N3.frac (159757341285) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G009082P08LogValue.hi = N3.frac (79878671499) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159757341285 : Int) * 549755813888 = (159757341285 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G009082P08LogPositive.lo = q11EdgeS000G009082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79878671499 : Int) * 274877906944 = (79878671499 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G009082P08LogPositive.hi = q11EdgeS000G009082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P08AtanMagnitude : Rat := ((206486724694792352377 : Rat) / 2979673575000000000)
def q11EdgeS000G009082P08AtanReduced : Rat := ((2979673575000000000 : Rat) / 206486724694792352377)
def q11EdgeS000G009082P08AtanRatio : Rat := ((2979673575000000000 : Rat) / 206486724694792352377)
def q11EdgeS000G009082P08AtanDown : Rat := ((15866326261 : Rat) / 1099511627776)
def q11EdgeS000G009082P08AtanUp : Rat := ((7933163131 : Rat) / 549755813888)
def q11EdgeS000G009082P08AtanIndex : Nat := 0
theorem q11EdgeS000G009082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P08AtanArgument = q11EdgeS000G009082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P08AtanArgument = N3.frac (206486724694792352377) (2979673575000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2979673575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2979673574999999999 rfl
  have hInt5 : (0 : Int) * 2979673575000000000 ≤ (206486724694792352377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206486724694792352377 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P08AtanMagnitude = N3.frac (206486724694792352377) (2979673575000000000) := rfl
  have hInt8 : (2979673575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2979673575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206486724694792352377 : Int) * 2979673575000000000 = (206486724694792352377 : Int) * 2979673575000000000 := rfl
  have hBridge11 : q11EdgeS000G009082P08AtanArgument = q11EdgeS000G009082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P08AtanMagnitude = q11EdgeS000G009082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P08AtanMagnitude = N3.frac (206486724694792352377) (2979673575000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2979673575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2979673574999999999 rfl
  have hInt5 : (1 : Int) * 2979673575000000000 < (206486724694792352377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203507051119792352376 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2979673575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2979673575000000000 * (206486724694792352377 : Int) = (2979673575000000000 : Int) * 1 * (206486724694792352377 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P08AtanMagnitude) = N3.frac (2979673575000000000) (206486724694792352377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P08AtanReduced = N3.frac (2979673575000000000) (206486724694792352377) := rfl
  have hInt14 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2979673575000000000 : Int) * 206486724694792352377 = (2979673575000000000 : Int) * 206486724694792352377 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P08AtanMagnitude) = q11EdgeS000G009082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P08AtanIndex_exact : atIdx q11EdgeS000G009082P08AtanReduced = q11EdgeS000G009082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P08AtanReduced = N3.frac (2979673575000000000) (206486724694792352377) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (206486724694792352377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206486724694792352376 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2979673575000000000 : Int) * 8 < (1 : Int) * 206486724694792352377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182649336094792352376 rfl
  have hBridge13 : q11EdgeS000G009082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P08AtanIndex]
theorem q11EdgeS000G009082P08AtanRatio_exact : (q11EdgeS000G009082P08AtanReduced - (q11EdgeS000G009082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P08AtanReduced * ((q11EdgeS000G009082P08AtanIndex : Rat) / 4)) = q11EdgeS000G009082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P08AtanReduced = N3.frac (2979673575000000000) (206486724694792352377) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2979673575000000000 : Int) * 1 - (0 : Int) * 206486724694792352377) * (206486724694792352377 : Int) = (2979673575000000000 : Int) * 206486724694792352377 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P08AtanReduced - ((q11EdgeS000G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2979673575000000000) (206486724694792352377) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2979673575000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 206486724694792352377 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P08AtanReduced * ((q11EdgeS000G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P08AtanReduced * ((q11EdgeS000G009082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2979673575000000000 : Int) * 1 * (206486724694792352377 : Int) = (2979673575000000000 : Int) * 206486724694792352377 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P08AtanReduced - ((q11EdgeS000G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P08AtanReduced * ((q11EdgeS000G009082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2979673575000000000) (206486724694792352377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P08AtanRatio = N3.frac (2979673575000000000) (206486724694792352377) := rfl
  have hInt35 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (206486724694792352377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2979673575000000000 : Int) * 206486724694792352377 = (2979673575000000000 : Int) * 206486724694792352377 := rfl
  have hBridge38 : ((q11EdgeS000G009082P08AtanReduced - ((q11EdgeS000G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P08AtanReduced * ((q11EdgeS000G009082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P08AtanDown_exact : rdn q11EdgeS000G009082P08AtanRatio = q11EdgeS000G009082P08AtanDown := by
  have hBridge1 : q11EdgeS000G009082P08AtanRatio = N3.frac (2979673575000000000) (206486724694792352377) := rfl
  have hInt2 : 0 < (206486724694792352377 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15866326261 : Int) * 206486724694792352377 ≤ (2979673575000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116522108738839127603 rfl
  have hInt4 : (2979673575000000000 : Int) * 1099511627776 < ((15866326261 : Int)+1) * 206486724694792352377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89964615955953224773 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P08AtanRatio) = N3.frac (15866326261) 1099511627776 := root129_rdn_cert (15866326261 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15866326261 : Int) * 1099511627776 = (15866326261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P08AtanRatio) = q11EdgeS000G009082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P08AtanUp_exact : rup q11EdgeS000G009082P08AtanRatio = q11EdgeS000G009082P08AtanUp := by
  have hBridge1 : q11EdgeS000G009082P08AtanRatio = N3.frac (2979673575000000000) (206486724694792352377) := rfl
  have hInt2 : 0 < (206486724694792352377 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15866326262 : Int)-1) * 206486724694792352377 < (2979673575000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116522108738839127602 rfl
  have hInt4 : (2979673575000000000 : Int) * 1099511627776 ≤ (15866326262 : Int) * 206486724694792352377 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89964615955953224774 rfl
  have hBridge5 : (rup q11EdgeS000G009082P08AtanRatio) = N3.frac (15866326262) 1099511627776 := root129_rup_cert (15866326262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P08AtanUp = N3.frac (7933163131) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15866326262 : Int) * 549755813888 = (7933163131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P08AtanRatio) = q11EdgeS000G009082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P08AtanH0 : Rat := ((8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G009082P08AtanH1 : Rat := ((2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G009082P08AtanH2 : Rat := ((1224242925540045025014843580796724108180614245092398993531123269709281399693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G009082P08AtanH3 : Rat := ((144665232265595155872224806364408531376946523795215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G009082P08AtanH4 : Rat := ((13295918352979736437606847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G009082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P08AtanP1 : Rat := ((251740309020498240121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G009082P08AtanP2 : Rat := ((63373183185735947604453652626058174094641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G009082P08AtanP3 : Rat := ((15953584718789810568526307484360111899105183258375772997291561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G009082P08AtanP4 : Rat := ((4016160347092845428928748118303583012675208682707431303917929508579819300024918881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G009082P08AtanP5 : Rat := ((1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G009082P08AtanP6 : Rat := ((254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G009082P08AtanH6_exact : hsum (-q11EdgeS000G009082P08AtanDown ^ 2) 6 0 = q11EdgeS000G009082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge8 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (-251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P08AtanH5_exact : hsum (-q11EdgeS000G009082P08AtanDown ^ 2) 5 1 = q11EdgeS000G009082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge8 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (-251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-251740309020498240121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH6)) = q11EdgeS000G009082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P08AtanDown ^ 2) 5 0 q11EdgeS000G009082P08AtanH6 q11EdgeS000G009082P08AtanH5 q11EdgeS000G009082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4d6eba27b28eb893 : q11EdgeS000G009082P08AtanH4 = N3.frac (13295918352979736437606847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanH4_exact : hsum (-q11EdgeS000G009082P08AtanDown ^ 2) 4 2 = q11EdgeS000G009082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge8 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (-251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P08AtanH4 = N3.frac (13295918352979736437606847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d6eba27b28eb893
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-251740309020498240121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-251740309020498240121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH5) = N3.frac (-251740309020498240121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-251740309020498240121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295918352979736437606847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH5)) = N3.frac (13295918352979736437606847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295918352979736437606847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295918352979736437606847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH5)) = q11EdgeS000G009082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P08AtanDown ^ 2) 4 1 q11EdgeS000G009082P08AtanH5 q11EdgeS000G009082P08AtanH4 q11EdgeS000G009082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8b5c7dc0a8c4b65 : q11EdgeS000G009082P08AtanH3 = N3.frac (144665232265595155872224806364408531376946523795215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanH3_exact : hsum (-q11EdgeS000G009082P08AtanDown ^ 2) 3 3 = q11EdgeS000G009082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge8 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (-251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P08AtanH3 = N3.frac (144665232265595155872224806364408531376946523795215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8b5c7dc0a8c4b65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P08AtanH4 = N3.frac (13295918352979736437606847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d6eba27b28eb893
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-251740309020498240121 : Int) * (13295918352979736437606847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3347118594890432848570296357641081284399708487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH4) = N3.frac (-3347118594890432848570296357641081284399708487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3347118594890432848570296357641081284399708487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144665232265595155872224806364408531376946523795215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH4)) = N3.frac (144665232265595155872224806364408531376946523795215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144665232265595155872224806364408531376946523795215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144665232265595155872224806364408531376946523795215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH4)) = q11EdgeS000G009082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P08AtanDown ^ 2) 3 2 q11EdgeS000G009082P08AtanH4 q11EdgeS000G009082P08AtanH3 q11EdgeS000G009082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_23c3064fc64983d9 : q11EdgeS000G009082P08AtanH2 = N3.frac (1224242925540045025014843580796724108180614245092398993531123269709281399693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanH2_exact : hsum (-q11EdgeS000G009082P08AtanDown ^ 2) 2 4 = q11EdgeS000G009082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge8 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (-251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P08AtanH2 = N3.frac (1224242925540045025014843580796724108180614245092398993531123269709281399693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_23c3064fc64983d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P08AtanH3 = N3.frac (144665232265595155872224806364408531376946523795215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8b5c7dc0a8c4b65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-251740309020498240121 : Int) * (144665232265595155872224806364408531376946523795215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-36418070275063077276317443623684657566419088480988889429965557300821015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH3) = N3.frac (-36418070275063077276317443623684657566419088480988889429965557300821015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-36418070275063077276317443623684657566419088480988889429965557300821015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224242925540045025014843580796724108180614245092398993531123269709281399693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH3)) = N3.frac (1224242925540045025014843580796724108180614245092398993531123269709281399693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224242925540045025014843580796724108180614245092398993531123269709281399693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224242925540045025014843580796724108180614245092398993531123269709281399693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH3)) = q11EdgeS000G009082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P08AtanDown ^ 2) 2 3 q11EdgeS000G009082P08AtanH3 q11EdgeS000G009082P08AtanH2 q11EdgeS000G009082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_07c0874f8c297d32 : q11EdgeS000G009082P08AtanH1 = N3.frac (2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanH1_exact : hsum (-q11EdgeS000G009082P08AtanDown ^ 2) 1 5 = q11EdgeS000G009082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge8 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (-251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P08AtanH1 = N3.frac (2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07c0874f8c297d32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P08AtanH2 = N3.frac (1224242925540045025014843580796724108180614245092398993531123269709281399693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_23c3064fc64983d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-251740309020498240121 : Int) * (1224242925540045025014843580796724108180614245092398993531123269709281399693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-308191292391609751925304819140339508489563973129038067415991113435044530196019821130266089682853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH2) = N3.frac (-308191292391609751925304819140339508489563973129038067415991113435044530196019821130266089682853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-308191292391609751925304819140339508489563973129038067415991113435044530196019821130266089682853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH2)) = N3.frac (2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH2)) = q11EdgeS000G009082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P08AtanDown ^ 2) 1 4 q11EdgeS000G009082P08AtanH2 q11EdgeS000G009082P08AtanH1 q11EdgeS000G009082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6cca02ee7edce3d1 : q11EdgeS000G009082P08AtanH0 = N3.frac (8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanH0_exact : hsum (-q11EdgeS000G009082P08AtanDown ^ 2) 0 6 = q11EdgeS000G009082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge8 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (-251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P08AtanH0 = N3.frac (8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cca02ee7edce3d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P08AtanH1 = N3.frac (2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_07c0874f8c297d32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-251740309020498240121 : Int) * (2466756835196259535414324765806692352857634159348804911221417065921228738746443815455390944322062427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-620982127970732625017369511688488099448900526401073632657900879657484186766850671512069673903477805430912520186598033667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH1) = N3.frac (-620982127970732625017369511688488099448900526401073632657900879657484186766850671512069673903477805430912520186598033667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-620982127970732625017369511688488099448900526401073632657900879657484186766850671512069673903477805430912520186598033667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH1)) = N3.frac (8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P08AtanDown ^ 2)) * q11EdgeS000G009082P08AtanH1)) = q11EdgeS000G009082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P08AtanDown ^ 2) 0 5 q11EdgeS000G009082P08AtanH1 q11EdgeS000G009082P08AtanH0 q11EdgeS000G009082P08AtanH1_exact hBridge33
theorem q11EdgeS000G009082P08AtanP0_exact : (q11EdgeS000G009082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_118d82698f259e29 : q11EdgeS000G009082P08AtanP1 = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanP1_exact : (q11EdgeS000G009082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P08AtanP1 = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_118d82698f259e29
  have hBridge2 : q11EdgeS000G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge10 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (251740309020498240121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P08AtanP0 * (q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251740309020498240121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (251740309020498240121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P08AtanP0 * (q11EdgeS000G009082P08AtanDown ^ 2)) = q11EdgeS000G009082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08AtanDown ^ 2) 0 q11EdgeS000G009082P08AtanP0 q11EdgeS000G009082P08AtanP1 q11EdgeS000G009082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7a7b1091f012f11 : q11EdgeS000G009082P08AtanP2 = N3.frac (63373183185735947604453652626058174094641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanP2_exact : (q11EdgeS000G009082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P08AtanP2 = N3.frac (63373183185735947604453652626058174094641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7a7b1091f012f11
  have hBridge2 : q11EdgeS000G009082P08AtanP1 = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_118d82698f259e29
  have hBridge3 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge10 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (251740309020498240121 : Int) * (251740309020498240121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63373183185735947604453652626058174094641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P08AtanP1 * (q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (63373183185735947604453652626058174094641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63373183185735947604453652626058174094641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63373183185735947604453652626058174094641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P08AtanP1 * (q11EdgeS000G009082P08AtanDown ^ 2)) = q11EdgeS000G009082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08AtanDown ^ 2) 1 q11EdgeS000G009082P08AtanP1 q11EdgeS000G009082P08AtanP2 q11EdgeS000G009082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7e0dcf6f76ca2c71 : q11EdgeS000G009082P08AtanP3 = N3.frac (15953584718789810568526307484360111899105183258375772997291561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanP3_exact : (q11EdgeS000G009082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P08AtanP3 = N3.frac (15953584718789810568526307484360111899105183258375772997291561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e0dcf6f76ca2c71
  have hBridge2 : q11EdgeS000G009082P08AtanP2 = N3.frac (63373183185735947604453652626058174094641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7a7b1091f012f11
  have hBridge3 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge10 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63373183185735947604453652626058174094641 : Int) * (251740309020498240121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15953584718789810568526307484360111899105183258375772997291561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P08AtanP2 * (q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (15953584718789810568526307484360111899105183258375772997291561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15953584718789810568526307484360111899105183258375772997291561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15953584718789810568526307484360111899105183258375772997291561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P08AtanP2 * (q11EdgeS000G009082P08AtanDown ^ 2)) = q11EdgeS000G009082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08AtanDown ^ 2) 2 q11EdgeS000G009082P08AtanP2 q11EdgeS000G009082P08AtanP3 q11EdgeS000G009082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_63911145f56c167a : q11EdgeS000G009082P08AtanP4 = N3.frac (4016160347092845428928748118303583012675208682707431303917929508579819300024918881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanP4_exact : (q11EdgeS000G009082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P08AtanP4 = N3.frac (4016160347092845428928748118303583012675208682707431303917929508579819300024918881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63911145f56c167a
  have hBridge2 : q11EdgeS000G009082P08AtanP3 = N3.frac (15953584718789810568526307484360111899105183258375772997291561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e0dcf6f76ca2c71
  have hBridge3 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge10 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15953584718789810568526307484360111899105183258375772997291561 : Int) * (251740309020498240121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4016160347092845428928748118303583012675208682707431303917929508579819300024918881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P08AtanP3 * (q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (4016160347092845428928748118303583012675208682707431303917929508579819300024918881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4016160347092845428928748118303583012675208682707431303917929508579819300024918881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4016160347092845428928748118303583012675208682707431303917929508579819300024918881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P08AtanP3 * (q11EdgeS000G009082P08AtanDown ^ 2)) = q11EdgeS000G009082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08AtanDown ^ 2) 3 q11EdgeS000G009082P08AtanP3 q11EdgeS000G009082P08AtanP4 q11EdgeS000G009082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_371cc525637f70b6 : q11EdgeS000G009082P08AtanP5 = N3.frac (1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanP5_exact : (q11EdgeS000G009082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P08AtanP5 = N3.frac (1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_371cc525637f70b6
  have hBridge2 : q11EdgeS000G009082P08AtanP4 = N3.frac (4016160347092845428928748118303583012675208682707431303917929508579819300024918881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_63911145f56c167a
  have hBridge3 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge10 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4016160347092845428928748118303583012675208682707431303917929508579819300024918881 : Int) * (251740309020498240121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P08AtanP4 * (q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P08AtanP4 * (q11EdgeS000G009082P08AtanDown ^ 2)) = q11EdgeS000G009082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08AtanDown ^ 2) 4 q11EdgeS000G009082P08AtanP4 q11EdgeS000G009082P08AtanP5 q11EdgeS000G009082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14253e616acf1c5f : q11EdgeS000G009082P08AtanP6 = N3.frac (254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanP6_exact : (q11EdgeS000G009082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P08AtanP6 = N3.frac (254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14253e616acf1c5f
  have hBridge2 : q11EdgeS000G009082P08AtanP5 = N3.frac (1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_371cc525637f70b6
  have hBridge3 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15866326261 : Int) * (15866326261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251740309020498240121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P08AtanDown ^ 2) = (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanDown) := pow_two q11EdgeS000G009082P08AtanDown
  have hBridge10 : (q11EdgeS000G009082P08AtanDown ^ 2) = N3.frac (251740309020498240121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1011029446853024379126908440168231262146921710192724727206493512388923708896457452509575157506284624601 : Int) * (251740309020498240121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P08AtanP5 * (q11EdgeS000G009082P08AtanDown ^ 2)) = N3.frac (254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P08AtanP5 * (q11EdgeS000G009082P08AtanDown ^ 2)) = q11EdgeS000G009082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P08AtanDown ^ 2) 5 q11EdgeS000G009082P08AtanP5 q11EdgeS000G009082P08AtanP6 q11EdgeS000G009082P08AtanP5_exact hBridge19
def q11EdgeS000G009082P08AtanSeries : QI := ⟨((2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Rat) / (45045 * 2 ^ 520)), ((2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G009082P08AtanShifted : QI := ⟨((2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Rat) / (45045 * 2 ^ 520)), ((2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G009082P08AtanPositive : QI := ⟨((4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G009082P08AtanValue : QI := ⟨((1711243601085 : Rat) / 1099511627776), ((1711243601087 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_59cc0c0825880e54 : q11EdgeS000G009082P08AtanSeries.lo = N3.frac (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4daafc36aaf08338 : q11EdgeS000G009082P08AtanSeries.hi = N3.frac (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanSeries_exact : atser q11EdgeS000G009082P08AtanRatio = q11EdgeS000G009082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P08AtanRatio q11EdgeS000G009082P08AtanDown q11EdgeS000G009082P08AtanUp q11EdgeS000G009082P08AtanH0 q11EdgeS000G009082P08AtanP6 q11EdgeS000G009082P08AtanSeries
    q11EdgeS000G009082P08AtanDown_exact q11EdgeS000G009082P08AtanUp_exact q11EdgeS000G009082P08AtanH0_exact q11EdgeS000G009082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P08AtanDown = N3.frac (15866326261) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P08AtanUp = N3.frac (7933163131) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G009082P08AtanH0 = N3.frac (8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cca02ee7edce3d1
  have hBridge7 : q11EdgeS000G009082P08AtanP6 = N3.frac (254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14253e616acf1c5f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15866326261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15866326261 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15866326261 : Int) * (8946874845443167530532742561478747656452981671626858398325576769533686526101587888720209079441774108119973578365383466514173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (141954035314135245172714172623542660934972149208284901998281497126423875253227485872600998998557655752093790125044825148089037198597153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanH0) = N3.frac (141954035314135245172714172623542660934972149208284901998281497126423875253227485872600998998557655752093790125044825148089037198597153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15866326261 : Int) * (254516865379603759156936182461068859455276040770071471575421828260815908222397094625822764397156986469264959510641641816721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4038247625039808857686015772083144454904564400674291652304030395887215401915584850831793695486227728156920296450795190516796151210181 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanP6) = N3.frac (4038247625039808857686015772083144454904564400674291652304030395887215401915584850831793695486227728156920296450795190516796151210181) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4038247625039808857686015772083144454904564400674291652304030395887215401915584850831793695486227728156920296450795190516796151210181 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4038247625039808857686015772083144454904564400674291652304030395887215401915584850831793695486227728156920296450795190516796151210181 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanP6) / (13 : Rat)) = N3.frac (4038247625039808857686015772083144454904564400674291652304030395887215401915584850831793695486227728156920296450795190516796151210181) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((141954035314135245172714172623542660934972149208284901998281497126423875253227485872600998998557655752093790125044825148089037198597153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4038247625039808857686015772083144454904564400674291652304030395887215401915584850831793695486227728156920296450795190516796151210181 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanH0) - ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanP6) / (13 : Rat))) = N3.frac (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((141954035314135245172714172623542660934972149208284901998281497126423875253227485872600998998557655752093790125044825148089037198597153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4038247625039808857686015772083144454904564400674291652304030395887215401915584850831793695486227728156920296450795190516796151210181 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2230954680366684546540872619609967145603193076695007820453431130140452589906043842201064791158866782911335361453881598624518571350033688668925690217340089797229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanH0) + ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanP6) / (13 : Rat))) = N3.frac (2230954680366684546540872619609967145603193076695007820453431130140452589906043842201064791158866782911335361453881598624518571350033688668925690217340089797229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7933163131 : Int) * 1099511627776 - (15866326261 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G009082P08AtanUp - q11EdgeS000G009082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2230954680366684546540872619609967145603193076695007820453431130140452589906043842201064791158866782911335361453881598624518571350033688668925690217340089797229 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanH0) + ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P08AtanUp - q11EdgeS000G009082P08AtanDown)) = N3.frac (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P08AtanSeries.lo = N3.frac (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59cc0c0825880e54
  have hBridge52 : q11EdgeS000G009082P08AtanSeries.hi = N3.frac (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4daafc36aaf08338
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanH0) - ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanP6) / (13 : Rat))) = q11EdgeS000G009082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanH0) + ((q11EdgeS000G009082P08AtanDown * q11EdgeS000G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P08AtanUp - q11EdgeS000G009082P08AtanDown)) = q11EdgeS000G009082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d58a8d6d609619a4 : q11EdgeS000G009082P08AtanShifted.lo = N3.frac (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1fd9debdd213c0c : q11EdgeS000G009082P08AtanShifted.hi = N3.frac (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanShifted_exact : atanS q11EdgeS000G009082P08AtanReduced = q11EdgeS000G009082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P08AtanReduced q11EdgeS000G009082P08AtanRatio q11EdgeS000G009082P08AtanIndex q11EdgeS000G009082P08AtanSeries q11EdgeS000G009082P08AtanShifted
    q11EdgeS000G009082P08AtanIndex_exact q11EdgeS000G009082P08AtanRatio_exact q11EdgeS000G009082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P08AtanSeries.lo = N3.frac (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59cc0c0825880e54
  have hBridge5 : q11EdgeS000G009082P08AtanSeries.hi = N3.frac (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4daafc36aaf08338
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P08AtanSeries.lo) = N3.frac (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P08AtanSeries.hi) = N3.frac (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P08AtanShifted.lo = N3.frac (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d58a8d6d609619a4
  have hBridge17 : q11EdgeS000G009082P08AtanShifted.hi = N3.frac (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1fd9debdd213c0c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P08AtanSeries.lo) = q11EdgeS000G009082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P08AtanSeries.hi) = q11EdgeS000G009082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69bab914b277a4d7 : q11EdgeS000G009082P08AtanPositive.lo = N3.frac (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14c9987b9940aacc : q11EdgeS000G009082P08AtanPositive.hi = N3.frac (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P08AtanPositive_exact : atanP q11EdgeS000G009082P08AtanMagnitude = q11EdgeS000G009082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P08AtanMagnitude q11EdgeS000G009082P08AtanReduced q11EdgeS000G009082P08AtanShifted q11EdgeS000G009082P08AtanPositive
    q11EdgeS000G009082P08AtanReduced_exact q11EdgeS000G009082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P08AtanMagnitude = N3.frac (206486724694792352377) (2979673575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2979673575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2979673574999999999 rfl
  have hInt7 : (1 : Int) * 2979673575000000000 < (206486724694792352377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203507051119792352376 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P08AtanShifted.lo = N3.frac (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d58a8d6d609619a4
  have hBridge24 : q11EdgeS000G009082P08AtanShifted.hi = N3.frac (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1fd9debdd213c0c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2230954680507303709989856489672551192819226252937453423789774755630903315152368712176201133517185971323830357294776002736882332678359142733399231028961930775149 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P08AtanShifted.hi) = N3.frac (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2230954680366684546540844634553925619727809312605707284262358641509155917064893375270421292756131507908319097123571879066362443892379284658255408820012203242899 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P08AtanShifted.lo) = N3.frac (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P08AtanPositive.lo = N3.frac (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69bab914b277a4d7
  have hBridge46 : q11EdgeS000G009082P08AtanPositive.hi = N3.frac (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14c9987b9940aacc
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P08AtanShifted.hi) = q11EdgeS000G009082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P08AtanShifted.lo) = q11EdgeS000G009082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P08AtanValue_exact : atanI q11EdgeS000G009082P08AtanArgument = q11EdgeS000G009082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P08AtanArgument q11EdgeS000G009082P08AtanMagnitude q11EdgeS000G009082P08AtanPositive q11EdgeS000G009082P08AtanValue
    q11EdgeS000G009082P08AtanMagnitude_exact q11EdgeS000G009082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P08AtanArgument = N3.frac (206486724694792352377) (2979673575000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2979673575000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2979673574999999999 rfl
  have hInt7 : (0 : Int) * 2979673575000000000 ≤ (206486724694792352377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206486724694792352377 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P08AtanPositive.lo = N3.frac (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69bab914b277a4d7
  have hBridge10 : q11EdgeS000G009082P08AtanPositive.hi = N3.frac (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14c9987b9940aacc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711243601085 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2417388965696891806601400684853275175256927158070029662633110063592496485115423763387514483362878974095548032053616091347907370226715307340846499283902019520112748749737951232 rfl
  have hInt13 : (4589722512094776851242895107834879480951559890176341720578148224908824133596637887738819404003837295978567238572701874933359580337918878059436668720884695166146076811419436807 : Int) * 1099511627776 < ((1711243601085 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 531608632956742404093481913018708900975045661210167406212387129925310452065547543106823542813528081081685781676902776624296456195472843260897171221366818879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P08AtanPositive.lo) = N3.frac (1711243601085) 1099511627776 := root129_rdn_cert (1711243601085 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711243601087 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2417388981909764445779739150675459857828179365434670714926907643056023106824770408718219047275829638267906014787333475007611754690560634628115477075075786425878453218101428223 rfl
  have hInt17 : (4589722512097458948949157198167293800173434437067903219853492508906534082680021626317678958723789364413953190715516361908894032197441754726475571424791094284256609433965312249 : Int) * 1099511627776 ≤ (1711243601087 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 531608616743869764915143447196524218403793453845526353918589550461783830356200897776118978900577416909327798943185392964592071731627515973628193430193051974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G009082P08AtanPositive.hi) = N3.frac (1711243601087) 1099511627776 := root129_rup_cert (1711243601087 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P08AtanValue.lo = N3.frac (1711243601085) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082P08AtanValue.hi = N3.frac (1711243601087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711243601085 : Int) * 1099511627776 = (1711243601085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P08AtanPositive.lo) = q11EdgeS000G009082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711243601087 : Int) * 1099511627776 = (1711243601087 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P08AtanPositive.hi) = q11EdgeS000G009082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P08 : EV := ⟨⟨((-529025856525 : Rat) / 549755813888), ((-1058051711069 : Rat) / 1099511627776)⟩, ⟨((159757341285 : Rat) / 1099511627776), ((79878671499 : Rat) / 549755813888)⟩, ⟨((1711243601085 : Rat) / 1099511627776), ((1711243601087 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082P08AtU_exact : edge q11EdgeS000G009082P08U q11EdgeS000G009082Y = q11EdgeS000G009082P08 := by
  refine q11Edge082_exact q11EdgeS000G009082P08U q11EdgeS000G009082Y q11EdgeS000G009082P08LogArgument q11EdgeS000G009082P08AtanArgument q11EdgeS000G009082P08LogValue q11EdgeS000G009082P08AtanValue q11EdgeS000G009082P08
    q11EdgeS000G009082P08LogArgument_exact q11EdgeS000G009082P08AtanArgument_exact q11EdgeS000G009082P08LogValue_exact q11EdgeS000G009082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P08U = N3.frac (1445407072863546466639) (1250066367045031805000) := rfl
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
  have hInt18 : (0 : Int) * 1250066367045031805000 ≤ (1445407072863546466639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445407072863546466639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P08LogValue.lo = N3.frac (159757341285) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G009082P08LogValue.hi = N3.frac (79878671499) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159757341285 : Int) * (1099511627776 : Int) = (159757341285 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.lo) = N3.frac (159757341285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79878671499 : Int) * (549755813888 : Int) = (79878671499 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.hi) = N3.frac (79878671499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P08AtanValue.lo = N3.frac (1711243601085) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082P08AtanValue.hi = N3.frac (1711243601087) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159757341285 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-939754286491 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.lo) - (1 : Rat)) = N3.frac (-939754286491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1445407072863546466639 : Int) * (-939754286491 : Int) * (1374462506057713603009241415680000 : Int) = (-1358327492447926957960157579873749 : Int) * 1250066367045031805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1358327492447926957960157579873749) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1711243601085 : Int) * (4295195331430355009403879424 : Int) = (111539473030580346256640625 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P08AtanValue.lo) = N3.frac (111539473030580346256640625) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1358327492447926957960157579873749 : Int) * 4295195331430355009403879424 + (111539473030580346256640625 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (-1322634861078141247158032579873749 : Int) * 1374462506057713603009241415680000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P08AtanValue.lo)) = N3.frac (-1322634861078141247158032579873749) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79878671499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-469877142389 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.hi) - (1 : Rat)) = N3.frac (-469877142389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687231253028856801504620707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1445407072863546466639 : Int) * (-469877142389 : Int) * (687231253028856801504620707840000 : Int) = (-679163744985972321072451241260571 : Int) * 1250066367045031805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.hi) - (1 : Rat))) = N3.frac (-679163744985972321072451241260571) (687231253028856801504620707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1711243601087 : Int) * (4295195331430355009403879424 : Int) = (111539473030710706975546875 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P08AtanValue.hi) = N3.frac (111539473030710706975546875) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687231253028856801504620707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687231253028856801504620707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-679163744985972321072451241260571 : Int) * 4295195331430355009403879424 + (111539473030710706975546875 : Int) * 687231253028856801504620707840000) * (687231253028856801504620707840000 : Int) = (-661317429301058607956363741260571 : Int) * 687231253028856801504620707840000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P08AtanValue.hi)) = N3.frac (-661317429301058607956363741260571) (687231253028856801504620707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1058051713050 : Int) * 1374462506057713603009241415680000 ≤ (-1322634861078141247158032579873749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49170835040379030604631062347776 rfl
  have hInt80 : (-1322634861078141247158032579873749 : Int) * 1099511627776 < ((-1058051713050 : Int)+1) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1325291671017334572404610353332223 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P08AtanValue.lo))) = N3.frac (-1058051713050) 1099511627776 := root129_rdn_cert (-1058051713050 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687231253028856801504620707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1058051711069 : Int)-1) * 687231253028856801504620707840000 < (-661317429301058607956363741260571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515310923893168510110849411579903 rfl
  have hInt84 : (-661317429301058607956363741260571 : Int) * 1099511627776 ≤ (-1058051711069 : Int) * 687231253028856801504620707840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171920329135688291393771296260096 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P08AtanValue.hi))) = N3.frac (-1058051711069) 1099511627776 := root129_rup_cert (-1058051711069 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P08.g.lo = N3.frac (-529025856525) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1058051713050 : Int) * 549755813888 = (-529025856525 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P08AtanValue.lo))) = q11EdgeS000G009082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P08.g.hi = N3.frac (-1058051711069) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1058051711069 : Int) * 1099511627776 = (-1058051711069 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P08AtanValue.hi))) = q11EdgeS000G009082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P08.l.lo = N3.frac (159757341285) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159757341285 : Int) * 1099511627776 = (159757341285 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.lo) = q11EdgeS000G009082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P08.l.hi = N3.frac (79878671499) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79878671499 : Int) * 549755813888 = (79878671499 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P08LogValue.hi) = q11EdgeS000G009082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P08.a.lo = N3.frac (1711243601085) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711243601085 : Int) * 1099511627776 = (1711243601085 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082P08AtanValue.lo = q11EdgeS000G009082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P08.a.hi = N3.frac (1711243601087) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711243601087 : Int) * 1099511627776 = (1711243601087 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082P08AtanValue.hi = q11EdgeS000G009082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P08_exact : edge (q11EdgeS000G009082X - pinnedEdge 8) q11EdgeS000G009082Y = q11EdgeS000G009082P08 := by
  rw [q11EdgeS000G009082P08U_exact]
  exact q11EdgeS000G009082P08AtU_exact

end Li2Lean.P0.Q11Data
end
