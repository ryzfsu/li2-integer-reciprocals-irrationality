/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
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
def q11EdgeS000G027082P00U : Rat := ((673819345388814544719 : Rat) / 312639066994466405000)
def q11EdgeS000G027082P00LogArgument : Rat := ((454260410603235947118142578295043250788961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082P00AtanArgument : Rat := ((224606448462938181573 : Rat) / 5032123287500000000)
theorem q11EdgeS000G027082P00U_exact : q11EdgeS000G027082X - pinnedEdge 0 = q11EdgeS000G027082P00U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 32 - (8 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (673819345388814544719 : Int) * 312639066994466405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G027082X - pinnedEdge 0) = N3.frac (673819345388814544719) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082P00U = N3.frac (673819345388814544719) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673819345388814544719 : Int) * 312639066994466405000 = (673819345388814544719 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X - pinnedEdge 0) = q11EdgeS000G027082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082P00LogArgument_exact : q11EdgeS000G027082P00U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082P00LogArgument := by
  have hBridge1 : q11EdgeS000G027082P00U = N3.frac (673819345388814544719) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673819345388814544719 : Int) * (673819345388814544719 : Int) * (97743186211170453044118890673624025000000 : Int) = (454032510220210548849236328295043250788961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082P00U * q11EdgeS000G027082P00U) = N3.frac (454032510220210548849236328295043250788961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00U ^ 2) = (q11EdgeS000G027082P00U * q11EdgeS000G027082P00U) := pow_two q11EdgeS000G027082P00U
  have hBridge8 : (q11EdgeS000G027082P00U ^ 2) = N3.frac (454032510220210548849236328295043250788961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((454032510220210548849236328295043250788961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (454260410603235947118142578295043250788961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082P00U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (454260410603235947118142578295043250788961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082P00LogArgument = N3.frac (454260410603235947118142578295043250788961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454260410603235947118142578295043250788961 : Int) * 97743186211170453044118890673624025000000 = (454260410603235947118142578295043250788961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082P00U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082P00AtanArgument_exact : q11EdgeS000G027082P00U / q11EdgeS000G027082Y = q11EdgeS000G027082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G027082P00U = N3.frac (673819345388814544719) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673819345388814544719 : Int) * 62527813398893281 * (5032123287500000000 : Int) = (224606448462938181573 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082P00U / q11EdgeS000G027082Y) = N3.frac (224606448462938181573) (5032123287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082P00AtanArgument = N3.frac (224606448462938181573) (5032123287500000000) := rfl
  have hInt10 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224606448462938181573 : Int) * 5032123287500000000 = (224606448462938181573 : Int) * 5032123287500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082P00U / q11EdgeS000G027082Y) = q11EdgeS000G027082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082P00LogK : Int := 2
def q11EdgeS000G027082P00LogDown : Rat := ((1277492127219 : Rat) / 1099511627776)
def q11EdgeS000G027082P00LogUp : Rat := ((319373031805 : Rat) / 274877906944)
def q11EdgeS000G027082P00LogY : Rat := ((177980499443 : Rat) / 2377003754995)
theorem q11EdgeS000G027082P00LogK_exact : logRed q11EdgeS000G027082P00LogArgument = q11EdgeS000G027082P00LogK := by
  have hBridge1 : q11EdgeS000G027082P00LogArgument = N3.frac (454260410603235947118142578295043250788961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22667173020568762640340835549757428083359 : Int) * 454260410603235947118142578295043250788961 + (105345443735508202648382193273743719527313 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082P00LogArgument.num = (454260410603235947118142578295043250788961 : Int) ∧ q11EdgeS000G027082P00LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (-22667173020568762640340835549757428083359) (105345443735508202648382193273743719527313) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454260410603235947118142578295043250788961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454260410603235947118142578295043250788961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454260410603235947118142578295043250788961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454260410603235947118142578295043250788961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (454260410603235947118142578295043250788961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082P00LogArgument / pow2z (2 : Int)) = N3.frac (454260410603235947118142578295043250788961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (390972744844681812176475562694496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390972744844681812176475562694496099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454260410603235947118142578295043250788961 : Int) * 3 ≤ (4 : Int) * 390972744844681812176475562694496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201109747569019407351474515892854647633117 rfl
  have hBridge42 : (q11EdgeS000G027082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (390972744844681812176475562694496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390972744844681812176475562694496099999999 rfl
  have hInt45 : (2 : Int) * 390972744844681812176475562694496100000000 ≤ (454260410603235947118142578295043250788961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580835742120344217001476609496137552366883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G027082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454260410603235947118142578295043250788961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G027082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G027082P00LogDown_exact : rdn (q11EdgeS000G027082P00LogArgument / pow2z q11EdgeS000G027082P00LogK) = q11EdgeS000G027082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogArgument = N3.frac (454260410603235947118142578295043250788961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454260410603235947118142578295043250788961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (454260410603235947118142578295043250788961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P00LogArgument / pow2z q11EdgeS000G027082P00LogK) = N3.frac (454260410603235947118142578295043250788961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390972744844681812176475562694496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277492127219 : Int) * 390972744844681812176475562694496100000000 ≤ (454260410603235947118142578295043250788961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274202312340419626074709254993759461780736 rfl
  have hInt18 : (454260410603235947118142578295043250788961 : Int) * 1099511627776 < ((1277492127219 : Int)+1) * 390972744844681812176475562694496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116770432504262186101766307700736638219263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082P00LogArgument / pow2z q11EdgeS000G027082P00LogK)) = N3.frac (1277492127219) 1099511627776 := root129_rdn_cert (1277492127219 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P00LogDown = N3.frac (1277492127219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277492127219 : Int) * 1099511627776 = (1277492127219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082P00LogArgument / pow2z q11EdgeS000G027082P00LogK)) = q11EdgeS000G027082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P00LogUp_exact : rup (q11EdgeS000G027082P00LogArgument / pow2z q11EdgeS000G027082P00LogK) = q11EdgeS000G027082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G027082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G027082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogArgument = N3.frac (454260410603235947118142578295043250788961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454260410603235947118142578295043250788961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (454260410603235947118142578295043250788961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P00LogArgument / pow2z q11EdgeS000G027082P00LogK) = N3.frac (454260410603235947118142578295043250788961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390972744844681812176475562694496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277492127220 : Int)-1) * 390972744844681812176475562694496100000000 < (454260410603235947118142578295043250788961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274202312340419626074709254993759461780735 rfl
  have hInt18 : (454260410603235947118142578295043250788961 : Int) * 1099511627776 ≤ (1277492127220 : Int) * 390972744844681812176475562694496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116770432504262186101766307700736638219264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082P00LogArgument / pow2z q11EdgeS000G027082P00LogK)) = N3.frac (1277492127220) 1099511627776 := root129_rup_cert (1277492127220 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082P00LogUp = N3.frac (319373031805) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277492127220 : Int) * 274877906944 = (319373031805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082P00LogArgument / pow2z q11EdgeS000G027082P00LogK)) = q11EdgeS000G027082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082P00LogY_exact : logCoordinate q11EdgeS000G027082P00LogDown = q11EdgeS000G027082P00LogY := by
  have hBridge1 : q11EdgeS000G027082P00LogDown = N3.frac (1277492127219) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277492127219 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (177980499443 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082P00LogDown - (1 : Rat)) = N3.frac (177980499443) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277492127219 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377003754995 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082P00LogDown + (1 : Rat)) = N3.frac (2377003754995) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177980499443 : Int) * 1099511627776 * (2377003754995 : Int) = (177980499443 : Int) * 1099511627776 * (2377003754995 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082P00LogDown - (1 : Rat)) / (q11EdgeS000G027082P00LogDown + (1 : Rat))) = N3.frac (177980499443) (2377003754995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082P00LogDown = ((q11EdgeS000G027082P00LogDown - (1 : Rat)) / (q11EdgeS000G027082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082P00LogDown = N3.frac (177980499443) (2377003754995) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt23 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177980499443 : Int) * 2377003754995 = (177980499443 : Int) * 2377003754995 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082P00LogDown = q11EdgeS000G027082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082P00LogH0 : Rat := ((3998024973017601294369960130153972337833682837209904319915789900392571773014340354856852542329116316178983432152302255284715612 : Rat) / 3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125)
def q11EdgeS000G027082P00LogH1 : Rat := ((236219217962618024827724202886389019895740296971466375226850008332928111307821716163611797655276708263 : Rat) / 706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125)
def q11EdgeS000G027082P00LogH2 : Rat := ((25100693428426367813936634672837881946919968854683929083503971469103332774112 : Rat) / 125000698937920710984455773278624436184232009320742739045857784594880354578125)
def q11EdgeS000G027082P00LogH3 : Rat := ((3174336463460740127169012789747135756668657060487263 : Rat) / 22123442492479265912452882576978538160583297642933125)
def q11EdgeS000G027082P00LogH4 : Rat := ((62436708887501447371742516 : Rat) / 559364538274772668757552475)
def q11EdgeS000G027082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P00LogP1 : Rat := ((31677058181979723310249 : Rat) / 5650146851260329987450025)
def q11EdgeS000G027082P00LogP2 : Rat := ((1003436015064528533362038830958783258308442001 : Rat) / 31924159440807021518691028249608280174001872500625)
def q11EdgeS000G027082P00LogP3 : Rat := ((31785901031092952474945988911108571003027886185452329010481545368249 : Rat) / 180376188943608529559099239940295001708848498298330070773243556413968765625)
def q11EdgeS000G027082P00LogP4 : Rat := ((1006883836328580733745361525242935962364160014053342116722646644742350277340774983980884001 : Rat) / 1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625)
def q11EdgeS000G027082P00LogP5 : Rat := ((31895117865875400901171536513312433532426975869312437197887633504465067399816523656628372775817863802197003426249 : Rat) / 5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625)
def q11EdgeS000G027082P00LogP6 : Rat := ((1010343504358436019299448061360439573492384693782452270665942402208485257473409844951112970447058508727666983459742197148662065017326001 : Rat) / 32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625)
theorem q11EdgeS000G027082P00LogH6_exact : hsum (q11EdgeS000G027082P00LogY ^ 2) 6 0 = q11EdgeS000G027082P00LogH6 := by
  have hBridge1 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt2 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge6 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge8 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082P00LogH5_exact : hsum (q11EdgeS000G027082P00LogY ^ 2) 5 1 = q11EdgeS000G027082P00LogH5 := by
  have hBridge1 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt2 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge6 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge8 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31677058181979723310249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5650146851260329987450025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH6)) = q11EdgeS000G027082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 5 0 q11EdgeS000G027082P00LogH6 q11EdgeS000G027082P00LogH5 q11EdgeS000G027082P00LogH6_exact hBridge32
theorem q11EdgeS000G027082P00LogH4_exact : hsum (q11EdgeS000G027082P00LogY ^ 2) 4 2 = q11EdgeS000G027082P00LogH4 := by
  have hBridge1 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt2 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge6 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge8 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogH4 = N3.frac (62436708887501447371742516) (559364538274772668757552475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62151615363863629861950275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31677058181979723310249 : Int) * (1 : Int) * (62151615363863629861950275 : Int) = (31677058181979723310249 : Int) * 5650146851260329987450025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH5) = N3.frac (31677058181979723310249) (62151615363863629861950275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62151615363863629861950275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559364538274772668757552475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62151615363863629861950275 + (31677058181979723310249 : Int) * 9) * (559364538274772668757552475 : Int) = (62436708887501447371742516 : Int) * 9 * 62151615363863629861950275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH5)) = N3.frac (62436708887501447371742516) (559364538274772668757552475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559364538274772668757552475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559364538274772668757552475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62436708887501447371742516 : Int) * 559364538274772668757552475 = (62436708887501447371742516 : Int) * 559364538274772668757552475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH5)) = q11EdgeS000G027082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 4 1 q11EdgeS000G027082P00LogH5 q11EdgeS000G027082P00LogH4 q11EdgeS000G027082P00LogH5_exact hBridge32
theorem q11EdgeS000G027082P00LogH3_exact : hsum (q11EdgeS000G027082P00LogY ^ 2) 3 3 = q11EdgeS000G027082P00LogH3 := by
  have hBridge1 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt2 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge6 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge8 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogH3 = N3.frac (3174336463460740127169012789747135756668657060487263) (22123442492479265912452882576978538160583297642933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P00LogH4 = N3.frac (62436708887501447371742516) (559364538274772668757552475) := rfl
  have hInt19 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559364538274772668757552475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3160491784639895130350411796711219737226185377561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31677058181979723310249 : Int) * (62436708887501447371742516 : Int) * (3160491784639895130350411796711219737226185377561875 : Int) = (1977811260120713831228713290845145634638811846484 : Int) * 5650146851260329987450025 * 559364538274772668757552475 := rfl
  have hBridge23 : ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH4) = N3.frac (1977811260120713831228713290845145634638811846484) (3160491784639895130350411796711219737226185377561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3160491784639895130350411796711219737226185377561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22123442492479265912452882576978538160583297642933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3160491784639895130350411796711219737226185377561875 + (1977811260120713831228713290845145634638811846484 : Int) * 7) * (22123442492479265912452882576978538160583297642933125 : Int) = (3174336463460740127169012789747135756668657060487263 : Int) * 7 * 3160491784639895130350411796711219737226185377561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH4)) = N3.frac (3174336463460740127169012789747135756668657060487263) (22123442492479265912452882576978538160583297642933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22123442492479265912452882576978538160583297642933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22123442492479265912452882576978538160583297642933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3174336463460740127169012789747135756668657060487263 : Int) * 22123442492479265912452882576978538160583297642933125 = (3174336463460740127169012789747135756668657060487263 : Int) * 22123442492479265912452882576978538160583297642933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH4)) = q11EdgeS000G027082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 3 2 q11EdgeS000G027082P00LogH4 q11EdgeS000G027082P00LogH3 q11EdgeS000G027082P00LogH4_exact hBridge32
theorem q11EdgeS000G027082P00LogH2_exact : hsum (q11EdgeS000G027082P00LogY ^ 2) 2 4 = q11EdgeS000G027082P00LogH2 := by
  have hBridge1 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt2 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge6 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge8 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogH2 = N3.frac (25100693428426367813936634672837881946919968854683929083503971469103332774112) (125000698937920710984455773278624436184232009320742739045857784594880354578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P00LogH3 = N3.frac (3174336463460740127169012789747135756668657060487263) (22123442492479265912452882576978538160583297642933125) := rfl
  have hInt19 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22123442492479265912452882576978538160583297642933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125000698937920710984455773278624436184232009320742739045857784594880354578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31677058181979723310249 : Int) * (3174336463460740127169012789747135756668657060487263 : Int) * (125000698937920710984455773278624436184232009320742739045857784594880354578125 : Int) = (100553640842225617045480017112994710073566990535381274332414550127261858487 : Int) * 5650146851260329987450025 * 22123442492479265912452882576978538160583297642933125 := rfl
  have hBridge23 : ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH3) = N3.frac (100553640842225617045480017112994710073566990535381274332414550127261858487) (125000698937920710984455773278624436184232009320742739045857784594880354578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125000698937920710984455773278624436184232009320742739045857784594880354578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125000698937920710984455773278624436184232009320742739045857784594880354578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125000698937920710984455773278624436184232009320742739045857784594880354578125 + (100553640842225617045480017112994710073566990535381274332414550127261858487 : Int) * 5) * (125000698937920710984455773278624436184232009320742739045857784594880354578125 : Int) = (25100693428426367813936634672837881946919968854683929083503971469103332774112 : Int) * 5 * 125000698937920710984455773278624436184232009320742739045857784594880354578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH3)) = N3.frac (25100693428426367813936634672837881946919968854683929083503971469103332774112) (125000698937920710984455773278624436184232009320742739045857784594880354578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125000698937920710984455773278624436184232009320742739045857784594880354578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125000698937920710984455773278624436184232009320742739045857784594880354578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25100693428426367813936634672837881946919968854683929083503971469103332774112 : Int) * 125000698937920710984455773278624436184232009320742739045857784594880354578125 = (25100693428426367813936634672837881946919968854683929083503971469103332774112 : Int) * 125000698937920710984455773278624436184232009320742739045857784594880354578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH3)) = q11EdgeS000G027082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 2 3 q11EdgeS000G027082P00LogH3 q11EdgeS000G027082P00LogH2 q11EdgeS000G027082P00LogH3_exact hBridge32
theorem q11EdgeS000G027082P00LogH1_exact : hsum (q11EdgeS000G027082P00LogY ^ 2) 1 5 = q11EdgeS000G027082P00LogH1 := by
  have hBridge1 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt2 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge6 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge8 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogH1 = N3.frac (236219217962618024827724202886389019895740296971466375226850008332928111307821716163611797655276708263) (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P00LogH2 = N3.frac (25100693428426367813936634672837881946919968854683929083503971469103332774112) (125000698937920710984455773278624436184232009320742739045857784594880354578125) := rfl
  have hInt19 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125000698937920710984455773278624436184232009320742739045857784594880354578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31677058181979723310249 : Int) * (25100693428426367813936634672837881946919968854683929083503971469103332774112 : Int) * (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 : Int) = (795116126140298146971819761008453116250997125988493064740024231821662391854197923423563220811473888 : Int) * 5650146851260329987450025 * 125000698937920710984455773278624436184232009320742739045857784594880354578125 := rfl
  have hBridge23 : ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH2) = N3.frac (795116126140298146971819761008453116250997125988493064740024231821662391854197923423563220811473888) (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 + (795116126140298146971819761008453116250997125988493064740024231821662391854197923423563220811473888 : Int) * 3) * (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 : Int) = (236219217962618024827724202886389019895740296971466375226850008332928111307821716163611797655276708263 : Int) * 3 * 706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH2)) = N3.frac (236219217962618024827724202886389019895740296971466375226850008332928111307821716163611797655276708263) (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236219217962618024827724202886389019895740296971466375226850008332928111307821716163611797655276708263 : Int) * 706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 = (236219217962618024827724202886389019895740296971466375226850008332928111307821716163611797655276708263 : Int) * 706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH2)) = q11EdgeS000G027082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 1 4 q11EdgeS000G027082P00LogH2 q11EdgeS000G027082P00LogH1 q11EdgeS000G027082P00LogH2_exact hBridge32
theorem q11EdgeS000G027082P00LogH0_exact : hsum (q11EdgeS000G027082P00LogY ^ 2) 0 6 = q11EdgeS000G027082P00LogH0 := by
  have hBridge1 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt2 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge6 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge8 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082P00LogH0 = N3.frac (3998024973017601294369960130153972337833682837209904319915789900392571773014340354856852542329116316178983432152302255284715612) (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082P00LogH1 = N3.frac (236219217962618024827724202886389019895740296971466375226850008332928111307821716163611797655276708263) (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125) := rfl
  have hInt19 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31677058181979723310249 : Int) * (236219217962618024827724202886389019895740296971466375226850008332928111307821716163611797655276708263 : Int) * (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 : Int) = (7482729911103600929713888249476565140237999872269979869549412133959345218457262066567445649789541528579831722804494610887487 : Int) * 5650146851260329987450025 * 706272305509433180042257149376141700338467899536433646486329952303319346747902554720564703303395703125 := rfl
  have hBridge23 : ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH1) = N3.frac (7482729911103600929713888249476565140237999872269979869549412133959345218457262066567445649789541528579831722804494610887487) (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 + (7482729911103600929713888249476565140237999872269979869549412133959345218457262066567445649789541528579831722804494610887487 : Int) * 1) * (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 : Int) = (3998024973017601294369960130153972337833682837209904319915789900392571773014340354856852542329116316178983432152302255284715612 : Int) * 1 * 3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH1)) = N3.frac (3998024973017601294369960130153972337833682837209904319915789900392571773014340354856852542329116316178983432152302255284715612) (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3998024973017601294369960130153972337833682837209904319915789900392571773014340354856852542329116316178983432152302255284715612 : Int) * 3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 = (3998024973017601294369960130153972337833682837209904319915789900392571773014340354856852542329116316178983432152302255284715612 : Int) * 3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082P00LogY ^ 2) * q11EdgeS000G027082P00LogH1)) = q11EdgeS000G027082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 0 5 q11EdgeS000G027082P00LogH1 q11EdgeS000G027082P00LogH0 q11EdgeS000G027082P00LogH1_exact hBridge32
theorem q11EdgeS000G027082P00LogP0_exact : (q11EdgeS000G027082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P00LogP0 := by
  have hBridge1 : q11EdgeS000G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082P00LogP1_exact : (q11EdgeS000G027082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P00LogP1 := by
  have hBridge1 : q11EdgeS000G027082P00LogP1 = N3.frac (31677058181979723310249) (5650146851260329987450025) := rfl
  have hBridge2 : q11EdgeS000G027082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt4 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge8 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge10 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31677058181979723310249 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 1 * 5650146851260329987450025 := rfl
  have hBridge15 : (q11EdgeS000G027082P00LogP0 * (q11EdgeS000G027082P00LogY ^ 2)) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31677058181979723310249 : Int) * 5650146851260329987450025 = (31677058181979723310249 : Int) * 5650146851260329987450025 := rfl
  have hBridge19 : (q11EdgeS000G027082P00LogP0 * (q11EdgeS000G027082P00LogY ^ 2)) = q11EdgeS000G027082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 0 q11EdgeS000G027082P00LogP0 q11EdgeS000G027082P00LogP1 q11EdgeS000G027082P00LogP0_exact hBridge19
theorem q11EdgeS000G027082P00LogP2_exact : (q11EdgeS000G027082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P00LogP2 := by
  have hBridge1 : q11EdgeS000G027082P00LogP2 = N3.frac (1003436015064528533362038830958783258308442001) (31924159440807021518691028249608280174001872500625) := rfl
  have hBridge2 : q11EdgeS000G027082P00LogP1 = N3.frac (31677058181979723310249) (5650146851260329987450025) := rfl
  have hBridge3 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt4 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge8 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge10 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge9.trans hBridge8
  have hInt11 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31924159440807021518691028249608280174001872500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31677058181979723310249 : Int) * (31677058181979723310249 : Int) * (31924159440807021518691028249608280174001872500625 : Int) = (1003436015064528533362038830958783258308442001 : Int) * 5650146851260329987450025 * 5650146851260329987450025 := rfl
  have hBridge15 : (q11EdgeS000G027082P00LogP1 * (q11EdgeS000G027082P00LogY ^ 2)) = N3.frac (1003436015064528533362038830958783258308442001) (31924159440807021518691028249608280174001872500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31924159440807021518691028249608280174001872500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31924159440807021518691028249608280174001872500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003436015064528533362038830958783258308442001 : Int) * 31924159440807021518691028249608280174001872500625 = (1003436015064528533362038830958783258308442001 : Int) * 31924159440807021518691028249608280174001872500625 := rfl
  have hBridge19 : (q11EdgeS000G027082P00LogP1 * (q11EdgeS000G027082P00LogY ^ 2)) = q11EdgeS000G027082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 1 q11EdgeS000G027082P00LogP1 q11EdgeS000G027082P00LogP2 q11EdgeS000G027082P00LogP1_exact hBridge19
theorem q11EdgeS000G027082P00LogP3_exact : (q11EdgeS000G027082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P00LogP3 := by
  have hBridge1 : q11EdgeS000G027082P00LogP3 = N3.frac (31785901031092952474945988911108571003027886185452329010481545368249) (180376188943608529559099239940295001708848498298330070773243556413968765625) := rfl
  have hBridge2 : q11EdgeS000G027082P00LogP2 = N3.frac (1003436015064528533362038830958783258308442001) (31924159440807021518691028249608280174001872500625) := rfl
  have hBridge3 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt4 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge8 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge10 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge9.trans hBridge8
  have hInt11 : (31924159440807021518691028249608280174001872500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180376188943608529559099239940295001708848498298330070773243556413968765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1003436015064528533362038830958783258308442001 : Int) * (31677058181979723310249 : Int) * (180376188943608529559099239940295001708848498298330070773243556413968765625 : Int) = (31785901031092952474945988911108571003027886185452329010481545368249 : Int) * 31924159440807021518691028249608280174001872500625 * 5650146851260329987450025 := rfl
  have hBridge15 : (q11EdgeS000G027082P00LogP2 * (q11EdgeS000G027082P00LogY ^ 2)) = N3.frac (31785901031092952474945988911108571003027886185452329010481545368249) (180376188943608529559099239940295001708848498298330070773243556413968765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180376188943608529559099239940295001708848498298330070773243556413968765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180376188943608529559099239940295001708848498298330070773243556413968765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31785901031092952474945988911108571003027886185452329010481545368249 : Int) * 180376188943608529559099239940295001708848498298330070773243556413968765625 = (31785901031092952474945988911108571003027886185452329010481545368249 : Int) * 180376188943608529559099239940295001708848498298330070773243556413968765625 := rfl
  have hBridge19 : (q11EdgeS000G027082P00LogP2 * (q11EdgeS000G027082P00LogY ^ 2)) = q11EdgeS000G027082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 2 q11EdgeS000G027082P00LogP2 q11EdgeS000G027082P00LogP3 q11EdgeS000G027082P00LogP2_exact hBridge19
theorem q11EdgeS000G027082P00LogP4_exact : (q11EdgeS000G027082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P00LogP4 := by
  have hBridge1 : q11EdgeS000G027082P00LogP4 = N3.frac (1006883836328580733745361525242935962364160014053342116722646644742350277340774983980884001) (1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625) := rfl
  have hBridge2 : q11EdgeS000G027082P00LogP3 = N3.frac (31785901031092952474945988911108571003027886185452329010481545368249) (180376188943608529559099239940295001708848498298330070773243556413968765625) := rfl
  have hBridge3 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt4 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge8 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge10 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge9.trans hBridge8
  have hInt11 : (180376188943608529559099239940295001708848498298330070773243556413968765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31785901031092952474945988911108571003027886185452329010481545368249 : Int) * (31677058181979723310249 : Int) * (1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625 : Int) = (1006883836328580733745361525242935962364160014053342116722646644742350277340774983980884001 : Int) * 180376188943608529559099239940295001708848498298330070773243556413968765625 * 5650146851260329987450025 := rfl
  have hBridge15 : (q11EdgeS000G027082P00LogP3 * (q11EdgeS000G027082P00LogY ^ 2)) = N3.frac (1006883836328580733745361525242935962364160014053342116722646644742350277340774983980884001) (1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006883836328580733745361525242935962364160014053342116722646644742350277340774983980884001 : Int) * 1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625 = (1006883836328580733745361525242935962364160014053342116722646644742350277340774983980884001 : Int) * 1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625 := rfl
  have hBridge19 : (q11EdgeS000G027082P00LogP3 * (q11EdgeS000G027082P00LogY ^ 2)) = q11EdgeS000G027082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 3 q11EdgeS000G027082P00LogP3 q11EdgeS000G027082P00LogP4 q11EdgeS000G027082P00LogP3_exact hBridge19
theorem q11EdgeS000G027082P00LogP5_exact : (q11EdgeS000G027082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P00LogP5 := by
  have hBridge1 : q11EdgeS000G027082P00LogP5 = N3.frac (31895117865875400901171536513312433532426975869312437197887633504465067399816523656628372775817863802197003426249) (5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625) := rfl
  have hBridge2 : q11EdgeS000G027082P00LogP4 = N3.frac (1006883836328580733745361525242935962364160014053342116722646644742350277340774983980884001) (1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625) := rfl
  have hBridge3 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt4 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge8 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge10 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge9.trans hBridge8
  have hInt11 : (1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1006883836328580733745361525242935962364160014053342116722646644742350277340774983980884001 : Int) * (31677058181979723310249 : Int) * (5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625 : Int) = (31895117865875400901171536513312433532426975869312437197887633504465067399816523656628372775817863802197003426249 : Int) * 1019151956002068080869057935607708081296490475521549273429047550221240038597261983723758590625390625 * 5650146851260329987450025 := rfl
  have hBridge15 : (q11EdgeS000G027082P00LogP4 * (q11EdgeS000G027082P00LogY ^ 2)) = N3.frac (31895117865875400901171536513312433532426975869312437197887633504465067399816523656628372775817863802197003426249) (5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31895117865875400901171536513312433532426975869312437197887633504465067399816523656628372775817863802197003426249 : Int) * 5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625 = (31895117865875400901171536513312433532426975869312437197887633504465067399816523656628372775817863802197003426249 : Int) * 5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625 := rfl
  have hBridge19 : (q11EdgeS000G027082P00LogP4 * (q11EdgeS000G027082P00LogY ^ 2)) = q11EdgeS000G027082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 4 q11EdgeS000G027082P00LogP4 q11EdgeS000G027082P00LogP5 q11EdgeS000G027082P00LogP4_exact hBridge19
theorem q11EdgeS000G027082P00LogP6_exact : (q11EdgeS000G027082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P00LogP6 := by
  have hBridge1 : q11EdgeS000G027082P00LogP6 = N3.frac (1010343504358436019299448061360439573492384693782452270665942402208485257473409844951112970447058508727666983459742197148662065017326001) (32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625) := rfl
  have hBridge2 : q11EdgeS000G027082P00LogP5 = N3.frac (31895117865875400901171536513312433532426975869312437197887633504465067399816523656628372775817863802197003426249) (5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625) := rfl
  have hBridge3 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hInt4 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge8 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge10 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge9.trans hBridge8
  have hInt11 : (5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31895117865875400901171536513312433532426975869312437197887633504465067399816523656628372775817863802197003426249 : Int) * (31677058181979723310249 : Int) * (32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625 : Int) = (1010343504358436019299448061360439573492384693782452270665942402208485257473409844951112970447058508727666983459742197148662065017326001 : Int) * 5758358215160891332525607852676040076036716936995143347830072854630032363341822644719026113534382070202602598022363291015625 * 5650146851260329987450025 := rfl
  have hBridge15 : (q11EdgeS000G027082P00LogP5 * (q11EdgeS000G027082P00LogY ^ 2)) = N3.frac (1010343504358436019299448061360439573492384693782452270665942402208485257473409844951112970447058508727666983459742197148662065017326001) (32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010343504358436019299448061360439573492384693782452270665942402208485257473409844951112970447058508727666983459742197148662065017326001 : Int) * 32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625 = (1010343504358436019299448061360439573492384693782452270665942402208485257473409844951112970447058508727666983459742197148662065017326001 : Int) * 32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625 := rfl
  have hBridge19 : (q11EdgeS000G027082P00LogP5 * (q11EdgeS000G027082P00LogY ^ 2)) = q11EdgeS000G027082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00LogY ^ 2) 5 q11EdgeS000G027082P00LogP5 q11EdgeS000G027082P00LogP6 q11EdgeS000G027082P00LogP5_exact hBridge19
def q11EdgeS000G027082P00LogPositive : QI := ⟨((1689209549089 : Rat) / 1099511627776), ((844604774545 : Rat) / 549755813888)⟩
theorem q11EdgeS000G027082P00LogPositive_exact : logPos q11EdgeS000G027082P00LogArgument q11EdgeS000G027082P00LogK = q11EdgeS000G027082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082P00LogArgument q11EdgeS000G027082P00LogK q11EdgeS000G027082P00LogDown q11EdgeS000G027082P00LogUp q11EdgeS000G027082P00LogY q11EdgeS000G027082P00LogH0 q11EdgeS000G027082P00LogP6 q11EdgeS000G027082P00LogPositive
    q11EdgeS000G027082P00LogDown_exact q11EdgeS000G027082P00LogUp_exact q11EdgeS000G027082P00LogY_exact q11EdgeS000G027082P00LogH0_exact q11EdgeS000G027082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P00LogDown = N3.frac (1277492127219) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P00LogUp = N3.frac (319373031805) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G027082P00LogY = N3.frac (177980499443) (2377003754995) := rfl
  have hBridge7 : q11EdgeS000G027082P00LogH0 = N3.frac (3998024973017601294369960130153972337833682837209904319915789900392571773014340354856852542329116316178983432152302255284715612) (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125) := rfl
  have hBridge8 : q11EdgeS000G027082P00LogP6 = N3.frac (1010343504358436019299448061360439573492384693782452270665942402208485257473409844951112970447058508727666983459742197148662065017326001) (32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277492127219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277492127218 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377003754995 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377003754994 rfl
  have hInt15 : (0 : Int) * 2377003754995 ≤ (177980499443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177980499443 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G027082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177980499443 : Int) * (3998024973017601294369960130153972337833682837209904319915789900392571773014340354856852542329116316178983432152302255284715612 : Int) * (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 : Int) = (711570481483259277201808767980801281178045196034676035484855538173725145928316325958612466254740420434375772634489059837868970787979404116 : Int) * 2377003754995 * 3990542243106497693440246241904495772693444837337634340046240488258612427795883092790285096679326774650403600429497760673828125 := rfl
  have hBridge21 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0) = N3.frac (711570481483259277201808767980801281178045196034676035484855538173725145928316325958612466254740420434375772634489059837868970787979404116) (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (711570481483259277201808767980801281178045196034676035484855538173725145928316325958612466254740420434375772634489059837868970787979404116 : Int) * (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 : Int) = (1423140962966518554403617535961602562356090392069352070969711076347450291856632651917224932509480840868751545268978119675737941575958808232 : Int) * 1 * 9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) = N3.frac (1423140962966518554403617535961602562356090392069352070969711076347450291856632651917224932509480840868751545268978119675737941575958808232) (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77337170962299941759595227907408947339159707907598648788472564569615713978823995494023921904967473879416810705408423629701392006849379483646941078812254638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177980499443 : Int) * (1010343504358436019299448061360439573492384693782452270665942402208485257473409844951112970447058508727666983459742197148662065017326001 : Int) * (77337170962299941759595227907408947339159707907598648788472564569615713978823995494023921904967473879416810705408423629701392006849379483646941078812254638671875 : Int) = (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443 : Int) * 2377003754995 * 32535569537820363942708340284940984050142744864048127055984732849063436857326004804022933455141970756664841936352661689162184480981263913086181640625 := rfl
  have hBridge31 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) = N3.frac (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443) (77337170962299941759595227907408947339159707907598648788472564569615713978823995494023921904967473879416810705408423629701392006849379483646941078812254638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377003754995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (177980499443 : Int) * (177980499443 : Int) * (5650146851260329987450025 : Int) = (31677058181979723310249 : Int) * 2377003754995 * 2377003754995 := rfl
  have hBridge36 : (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) = N3.frac (31677058181979723310249) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G027082P00LogY ^ 2) = (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogY) := pow_two q11EdgeS000G027082P00LogY
  have hBridge38 : (q11EdgeS000G027082P00LogY ^ 2) = N3.frac (31677058181979723310249) (5650146851260329987450025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5650146851260329987450025 - (31677058181979723310249 : Int) * 1) * (5650146851260329987450025 : Int) = (5618469793078350264139776 : Int) * 1 * 5650146851260329987450025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2)) = N3.frac (5618469793078350264139776) (5650146851260329987450025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77337170962299941759595227907408947339159707907598648788472564569615713978823995494023921904967473879416810705408423629701392006849379483646941078812254638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5650146851260329987450025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76903586822153915475707878023394258201464954330366214595358785886425189874869191842475484947985168577616575452273963867878932311812936824477448981708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5618469793078350264139776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443 : Int) * 5650146851260329987450025 * (76903586822153915475707878023394258201464954330366214595358785886425189874869191842475484947985168577616575452273963867878932311812936824477448981708800000000000 : Int) = (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443 : Int) * 77337170962299941759595227907408947339159707907598648788472564569615713978823995494023921904967473879416810705408423629701392006849379483646941078812254638671875 * (5618469793078350264139776 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))) = N3.frac (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443) (76903586822153915475707878023394258201464954330366214595358785886425189874869191842475484947985168577616575452273963867878932311812936824477448981708800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76903586822153915475707878023394258201464954330366214595358785886425189874869191842475484947985168577616575452273963867878932311812936824477448981708800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443 : Int) * (38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000 : Int) = (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443 : Int) * 1 * 76903586822153915475707878023394258201464954330366214595358785886425189874869191842475484947985168577616575452273963867878932311812936824477448981708800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2)))) = N3.frac (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443) (38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G027082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G027082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G027082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G027082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((319373031805 : Int) * 1099511627776 - (1277492127219 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G027082P00LogUp - q11EdgeS000G027082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277492127219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277492127219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277492127219 : Int) = (1 : Int) * 1099511627776 * (1277492127219 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G027082P00LogUp - q11EdgeS000G027082P00LogDown) / q11EdgeS000G027082P00LogDown) = N3.frac (1) (1277492127219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12817264470358985912617979670565709700244159055061035765893130981070864979144865307079247491330861429602762575378993977979822051968822804079574830284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1423140962966518554403617535961602562356090392069352070969711076347450291856632651917224932509480840868751545268978119675737941575958808232 : Int) * 38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000 - (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443 : Int) * 9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375) * (12817264470358985912617979670565709700244159055061035765893130981070864979144865307079247491330861429602762575378993977979822051968822804079574830284800000000000 : Int) = (1923009743078299760973875607823818611141093249714765765131062707479290788350421732893222056009578841596763256792873903917972711558898707298868958477045795661823 : Int) * 9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 * 38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) = N3.frac (1923009743078299760973875607823818611141093249714765765131062707479290788350421732893222056009578841596763256792873903917972711558898707298868958477045795661823) (12817264470358985912617979670565709700244159055061035765893130981070864979144865307079247491330861429602762575378993977979822051968822804079574830284800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G027082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12817264470358985912617979670565709700244159055061035765893130981070864979144865307079247491330861429602762575378993977979822051968822804079574830284800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1923009743078299760973875607823818611141093249714765765131062707479290788350421732893222056009578841596763256792873903917972711558898707298868958477045795661823 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 12817264470358985912617979670565709700244159055061035765893130981070864979144865307079247491330861429602762575378993977979822051968822804079574830284800000000000) * (125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 : Int) = (192299914094914876429931637143927319143471930290582392853644712624864875726188814966396998429338445796310258907226443607446497598545770931429035303066283455635529262343 : Int) * 12817264470358985912617979670565709700244159055061035765893130981070864979144865307079247491330861429602762575378993977979822051968822804079574830284800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) + ((q11EdgeS000G027082P00LogK : Rat) * L2.lo)) = N3.frac (192299914094914876429931637143927319143471930290582392853644712624864875726188814966396998429338445796310258907226443607446497598545770931429035303066283455635529262343) (125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1098622668887913078224398257477060831449499347576660208505125512663216998212417026321078356399788122537379649318199483826841890168756240349677842595840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1423140962966518554403617535961602562356090392069352070969711076347450291856632651917224932509480840868751545268978119675737941575958808232 : Int) * 38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000 + (179821441514705290005276552935169145332196531556489471922433846955337392337619932496632278398882772373592944188346136332541044851011420106329917443 : Int) * 9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375) * (1098622668887913078224398257477060831449499347576660208505125512663216998212417026321078356399788122537379649318199483826841890168756240349677842595840000000000 : Int) = (164829406549578826451561606687184753900832859640998905384465745753763349507005024956124040225535136838488215312096254218351280769981748685323111379181429909153 : Int) * 9485533896330315170990771696664423571864422363373453804920172342523523949519187422964541686863346348732651536613183771883633294546240234375 * 38451793411076957737853939011697129100732477165183107297679392943212594937434595921237742473992584288808287726136981933939466155906468412238724490854400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) = N3.frac (164829406549578826451561606687184753900832859640998905384465745753763349507005024956124040225535136838488215312096254218351280769981748685323111379181429909153) (1098622668887913078224398257477060831449499347576660208505125512663216998212417026321078356399788122537379649318199483826841890168756240349677842595840000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1098622668887913078224398257477060831449499347576660208505125512663216998212417026321078356399788122537379649318199483826841890168756240349677842595840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277492127219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2563452894071797182523595934113141940048831811012207153178626196214172995828973061415849498266172285920552515075798795595964410393764560815914966056960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((164829406549578826451561606687184753900832859640998905384465745753763349507005024956124040225535136838488215312096254218351280769981748685323111379181429909153 : Int) * 1277492127219 + (1 : Int) * 1098622668887913078224398257477060831449499347576660208505125512663216998212417026321078356399788122537379649318199483826841890168756240349677842595840000000000) * (2563452894071797182523595934113141940048831811012207153178626196214172995828973061415849498266172285920552515075798795595964410393764560815914966056960000000000 : Int) = (384601948617690557499950351816347142683063856655573568099671583412101960672683008176373614247454726665208034250507518398983608829059982354323355365930003121357 : Int) * 1098622668887913078224398257477060831449499347576660208505125512663216998212417026321078356399788122537379649318199483826841890168756240349677842595840000000000 * 1277492127219 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) + ((q11EdgeS000G027082P00LogUp - q11EdgeS000G027082P00LogDown) / q11EdgeS000G027082P00LogDown)) = N3.frac (384601948617690557499950351816347142683063856655573568099671583412101960672683008176373614247454726665208034250507518398983608829059982354323355365930003121357) (2563452894071797182523595934113141940048831811012207153178626196214172995828973061415849498266172285920552515075798795595964410393764560815914966056960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G027082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2563452894071797182523595934113141940048831811012207153178626196214172995828973061415849498266172285920552515075798795595964410393764560815914966056960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((384601948617690557499950351816347142683063856655573568099671583412101960672683008176373614247454726665208034250507518398983608829059982354323355365930003121357 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2563452894071797182523595934113141940048831811012207153178626196214172995828973061415849498266172285920552515075798795595964410393764560815914966056960000000000) * (125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 : Int) = (192299914095014027079848733630242114788974488815037798075986348637475628524477677954197660003420325897320370327561652698619845818635216169990631616118450111427727989497 : Int) * 2563452894071797182523595934113141940048831811012207153178626196214172995828973061415849498266172285920552515075798795595964410393764560815914966056960000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) + ((q11EdgeS000G027082P00LogUp - q11EdgeS000G027082P00LogDown) / q11EdgeS000G027082P00LogDown)) + ((q11EdgeS000G027082P00LogK : Rat) * L2.hi)) = N3.frac (192299914095014027079848733630242114788974488815037798075986348637475628524477677954197660003420325897320370327561652698619845818635216169990631616118450111427727989497) (125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689209549089 : Int) * 125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 ≤ (192299914094914876429931637143927319143471930290582392853644712624864875726188814966396998429338445796310258907226443607446497598545770931429035303066283455635529262343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13307881492180405628789480746647937204760833563453514326737222526187901379048797182831492853954431352835226097335282271257700406760831362560940600439059818032469639168 rfl
  have hInt114 : (192299914094914876429931637143927319143471930290582392853644712624864875726188814966396998429338445796310258907226443607446497598545770931429035303066283455635529262343 : Int) * 1099511627776 < ((1689209549089 : Int)+1) * 125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111860716851169066174120476973720321586686032208626913074562884710832264432912778081614283428573512295629252177850205794951499319497203833528657351560940181967530360831 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) + ((q11EdgeS000G027082P00LogK : Rat) * L2.lo))) = N3.frac (1689209549089) 1099511627776 := root129_rdn_cert (1689209549089 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689209549090 : Int)-1) * 125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 < (192299914095014027079848733630242114788974488815037798075986348637475628524477677954197660003420325897320370327561652698619845818635216169990631616118450111427727989497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122325173977575482748420548485962714001428133501996928931288095253522632547993034711293895422045340960728321498656977529875938974434238367548775114149781113202301468671 rfl
  have hInt118 : (192299914095014027079848733630242114788974488815037798075986348637475628524477677954197660003420325897320370327561652698619845818635216169990631616118450111427727989497 : Int) * 1099511627776 ≤ (1689209549090 : Int) * 125168598343349471802909957720368258791446865772080427401300107237020165811961575264445776282527943648464478275185488066209199726258035196089597952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2843424365773989054489409234405544790018732270083498470012011983497533263968540553151880860482602687736156776528510536333260751823796828540822837850218886797698531328 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) + ((q11EdgeS000G027082P00LogUp - q11EdgeS000G027082P00LogDown) / q11EdgeS000G027082P00LogDown)) + ((q11EdgeS000G027082P00LogK : Rat) * L2.hi))) = N3.frac (1689209549090) 1099511627776 := root129_rup_cert (1689209549090 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G027082P00LogPositive.lo = N3.frac (1689209549089) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G027082P00LogPositive.hi = N3.frac (844604774545) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689209549089 : Int) * 1099511627776 = (1689209549089 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) + ((q11EdgeS000G027082P00LogK : Rat) * L2.lo))) = q11EdgeS000G027082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689209549090 : Int) * 549755813888 = (844604774545 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G027082P00LogY * q11EdgeS000G027082P00LogP6) / ((1 : Rat) - (q11EdgeS000G027082P00LogY ^ 2))))) + ((q11EdgeS000G027082P00LogUp - q11EdgeS000G027082P00LogDown) / q11EdgeS000G027082P00LogDown)) + ((q11EdgeS000G027082P00LogK : Rat) * L2.hi))) = q11EdgeS000G027082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G027082P00LogValue : QI := ⟨((1689209549089 : Rat) / 1099511627776), ((844604774545 : Rat) / 549755813888)⟩
theorem q11EdgeS000G027082P00LogValue_exact : logI q11EdgeS000G027082P00LogArgument = q11EdgeS000G027082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082P00LogArgument q11EdgeS000G027082P00LogK q11EdgeS000G027082P00LogPositive q11EdgeS000G027082P00LogValue q11EdgeS000G027082P00LogK_exact q11EdgeS000G027082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P00LogArgument = N3.frac (454260410603235947118142578295043250788961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (454260410603235947118142578295043250788961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454260410603235947118142578295043250788960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P00LogPositive.lo = N3.frac (1689209549089) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082P00LogPositive.hi = N3.frac (844604774545) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G027082P00LogValue.lo = N3.frac (1689209549089) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082P00LogValue.hi = N3.frac (844604774545) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689209549089 : Int) * 1099511627776 = (1689209549089 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082P00LogPositive.lo = q11EdgeS000G027082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844604774545 : Int) * 549755813888 = (844604774545 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G027082P00LogPositive.hi = q11EdgeS000G027082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082P00AtanMagnitude : Rat := ((224606448462938181573 : Rat) / 5032123287500000000)
def q11EdgeS000G027082P00AtanReduced : Rat := ((5032123287500000000 : Rat) / 224606448462938181573)
def q11EdgeS000G027082P00AtanRatio : Rat := ((5032123287500000000 : Rat) / 224606448462938181573)
def q11EdgeS000G027082P00AtanDown : Rat := ((24633656357 : Rat) / 1099511627776)
def q11EdgeS000G027082P00AtanUp : Rat := ((12316828179 : Rat) / 549755813888)
def q11EdgeS000G027082P00AtanIndex : Nat := 0
theorem q11EdgeS000G027082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082P00AtanArgument = q11EdgeS000G027082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082P00AtanArgument = N3.frac (224606448462938181573) (5032123287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt5 : (0 : Int) * 5032123287500000000 ≤ (224606448462938181573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224606448462938181573 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082P00AtanMagnitude = N3.frac (224606448462938181573) (5032123287500000000) := rfl
  have hInt8 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (224606448462938181573 : Int) * 5032123287500000000 = (224606448462938181573 : Int) * 5032123287500000000 := rfl
  have hBridge11 : q11EdgeS000G027082P00AtanArgument = q11EdgeS000G027082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082P00AtanMagnitude = q11EdgeS000G027082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G027082P00AtanMagnitude = N3.frac (224606448462938181573) (5032123287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt5 : (1 : Int) * 5032123287500000000 < (224606448462938181573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219574325175438181572 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5032123287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5032123287500000000 * (224606448462938181573 : Int) = (5032123287500000000 : Int) * 1 * (224606448462938181573 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082P00AtanMagnitude) = N3.frac (5032123287500000000) (224606448462938181573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082P00AtanReduced = N3.frac (5032123287500000000) (224606448462938181573) := rfl
  have hInt14 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5032123287500000000 : Int) * 224606448462938181573 = (5032123287500000000 : Int) * 224606448462938181573 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082P00AtanMagnitude) = q11EdgeS000G027082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082P00AtanIndex_exact : atIdx q11EdgeS000G027082P00AtanReduced = q11EdgeS000G027082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G027082P00AtanReduced = N3.frac (5032123287500000000) (224606448462938181573) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (224606448462938181573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224606448462938181572 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5032123287500000000 : Int) * 8 < (1 : Int) * 224606448462938181573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184349462162938181572 rfl
  have hBridge13 : q11EdgeS000G027082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082P00AtanIndex]
theorem q11EdgeS000G027082P00AtanRatio_exact : (q11EdgeS000G027082P00AtanReduced - (q11EdgeS000G027082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082P00AtanReduced * ((q11EdgeS000G027082P00AtanIndex : Rat) / 4)) = q11EdgeS000G027082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G027082P00AtanReduced = N3.frac (5032123287500000000) (224606448462938181573) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5032123287500000000 : Int) * 1 - (0 : Int) * 224606448462938181573) * (224606448462938181573 : Int) = (5032123287500000000 : Int) * 224606448462938181573 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082P00AtanReduced - ((q11EdgeS000G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5032123287500000000) (224606448462938181573) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5032123287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224606448462938181573 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082P00AtanReduced * ((q11EdgeS000G027082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082P00AtanReduced * ((q11EdgeS000G027082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5032123287500000000 : Int) * 1 * (224606448462938181573 : Int) = (5032123287500000000 : Int) * 224606448462938181573 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P00AtanReduced - ((q11EdgeS000G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P00AtanReduced * ((q11EdgeS000G027082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5032123287500000000) (224606448462938181573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082P00AtanRatio = N3.frac (5032123287500000000) (224606448462938181573) := rfl
  have hInt35 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (224606448462938181573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5032123287500000000 : Int) * 224606448462938181573 = (5032123287500000000 : Int) * 224606448462938181573 := rfl
  have hBridge38 : ((q11EdgeS000G027082P00AtanReduced - ((q11EdgeS000G027082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082P00AtanReduced * ((q11EdgeS000G027082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082P00AtanDown_exact : rdn q11EdgeS000G027082P00AtanRatio = q11EdgeS000G027082P00AtanDown := by
  have hBridge1 : q11EdgeS000G027082P00AtanRatio = N3.frac (5032123287500000000) (224606448462938181573) := rfl
  have hInt2 : 0 < (224606448462938181573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24633656357 : Int) * 224606448462938181573 ≤ (5032123287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6391418196248290439 rfl
  have hInt4 : (5032123287500000000 : Int) * 1099511627776 < ((24633656357 : Int)+1) * 224606448462938181573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218215030266689891133 rfl
  have hBridge5 : (rdn q11EdgeS000G027082P00AtanRatio) = N3.frac (24633656357) 1099511627776 := root129_rdn_cert (24633656357 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24633656357 : Int) * 1099511627776 = (24633656357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082P00AtanRatio) = q11EdgeS000G027082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082P00AtanUp_exact : rup q11EdgeS000G027082P00AtanRatio = q11EdgeS000G027082P00AtanUp := by
  have hBridge1 : q11EdgeS000G027082P00AtanRatio = N3.frac (5032123287500000000) (224606448462938181573) := rfl
  have hInt2 : 0 < (224606448462938181573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24633656358 : Int)-1) * 224606448462938181573 < (5032123287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6391418196248290438 rfl
  have hInt4 : (5032123287500000000 : Int) * 1099511627776 ≤ (24633656358 : Int) * 224606448462938181573 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218215030266689891134 rfl
  have hBridge5 : (rup q11EdgeS000G027082P00AtanRatio) = N3.frac (24633656358) 1099511627776 := root129_rup_cert (24633656358 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082P00AtanUp = N3.frac (12316828179) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24633656358 : Int) * 549755813888 = (12316828179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082P00AtanRatio) = q11EdgeS000G027082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082P00AtanH0 : Rat := ((8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G027082P00AtanH1 : Rat := ((2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G027082P00AtanH2 : Rat := ((1223986189489460233537975589183345761588758899771154683786738539632270295213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G027082P00AtanH3 : Rat := ((144632198342769899156682801011957176721442695074639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G027082P00AtanH4 : Rat := ((13292722662531288023164895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082P00AtanP1 : Rat := ((606817025514766511449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082P00AtanP2 : Rat := ((368226902454588791359205799759373448079601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082P00AtanP3 : Rat := ((223446353662009645969158857042524396221036155512959535229851849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082P00AtanP4 : Rat := ((135591051691301248858900410881076402089450791192989274595066219260700475674832319201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082P00AtanP5 : Rat := ((82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082P00AtanP6 : Rat := ((49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082P00AtanH6_exact : hsum (-q11EdgeS000G027082P00AtanDown ^ 2) 6 0 = q11EdgeS000G027082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge8 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (-606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082P00AtanH5_exact : hsum (-q11EdgeS000G027082P00AtanDown ^ 2) 5 1 = q11EdgeS000G027082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge8 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (-606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-606817025514766511449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH6)) = q11EdgeS000G027082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P00AtanDown ^ 2) 5 0 q11EdgeS000G027082P00AtanH6 q11EdgeS000G027082P00AtanH5 q11EdgeS000G027082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_538091734d81c5c7 : q11EdgeS000G027082P00AtanH4 = N3.frac (13292722662531288023164895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanH4_exact : hsum (-q11EdgeS000G027082P00AtanDown ^ 2) 4 2 = q11EdgeS000G027082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge8 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (-606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P00AtanH4 = N3.frac (13292722662531288023164895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_538091734d81c5c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-606817025514766511449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-606817025514766511449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH5) = N3.frac (-606817025514766511449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-606817025514766511449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292722662531288023164895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH5)) = N3.frac (13292722662531288023164895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292722662531288023164895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292722662531288023164895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH5)) = q11EdgeS000G027082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P00AtanDown ^ 2) 4 1 q11EdgeS000G027082P00AtanH5 q11EdgeS000G027082P00AtanH4 q11EdgeS000G027082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21fea9a49243f02c : q11EdgeS000G027082P00AtanH3 = N3.frac (144632198342769899156682801011957176721442695074639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanH3_exact : hsum (-q11EdgeS000G027082P00AtanDown ^ 2) 3 3 = q11EdgeS000G027082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge8 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (-606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P00AtanH3 = N3.frac (144632198342769899156682801011957176721442695074639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21fea9a49243f02c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P00AtanH4 = N3.frac (13292722662531288023164895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_538091734d81c5c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-606817025514766511449 : Int) * (13292722662531288023164895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8066250427069963640285346707834603499232382855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH4) = N3.frac (-8066250427069963640285346707834603499232382855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8066250427069963640285346707834603499232382855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144632198342769899156682801011957176721442695074639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH4)) = N3.frac (144632198342769899156682801011957176721442695074639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144632198342769899156682801011957176721442695074639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144632198342769899156682801011957176721442695074639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH4)) = q11EdgeS000G027082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P00AtanDown ^ 2) 3 2 q11EdgeS000G027082P00AtanH4 q11EdgeS000G027082P00AtanH3 q11EdgeS000G027082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_59be3ff1bbff3b53 : q11EdgeS000G027082P00AtanH2 = N3.frac (1223986189489460233537975589183345761588758899771154683786738539632270295213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanH2_exact : hsum (-q11EdgeS000G027082P00AtanDown ^ 2) 2 4 = q11EdgeS000G027082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge8 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (-606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P00AtanH2 = N3.frac (1223986189489460233537975589183345761588758899771154683786738539632270295213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59be3ff1bbff3b53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P00AtanH3 = N3.frac (144632198342769899156682801011957176721442695074639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21fea9a49243f02c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-606817025514766511449 : Int) * (144632198342769899156682801011957176721442695074639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-87765280392021372649915766299353975937488152729850838306911572703041911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH3) = N3.frac (-87765280392021372649915766299353975937488152729850838306911572703041911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-87765280392021372649915766299353975937488152729850838306911572703041911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223986189489460233537975589183345761588758899771154683786738539632270295213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH3)) = N3.frac (1223986189489460233537975589183345761588758899771154683786738539632270295213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223986189489460233537975589183345761588758899771154683786738539632270295213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223986189489460233537975589183345761588758899771154683786738539632270295213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH3)) = q11EdgeS000G027082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P00AtanDown ^ 2) 2 3 q11EdgeS000G027082P00AtanH3 q11EdgeS000G027082P00AtanH2 q11EdgeS000G027082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6bccbbb5e3ac5a6e : q11EdgeS000G027082P00AtanH1 = N3.frac (2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanH1_exact : hsum (-q11EdgeS000G027082P00AtanDown ^ 2) 1 5 = q11EdgeS000G027082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge8 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (-606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P00AtanH1 = N3.frac (2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bccbbb5e3ac5a6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P00AtanH2 = N3.frac (1223986189489460233537975589183345761588758899771154683786738539632270295213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_59be3ff1bbff3b53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-606817025514766511449 : Int) * (1223986189489460233537975589183345761588758899771154683786738539632270295213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-742735658777147628596563686323216579499281225544410748639033156083954973673009008495625374393637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH2) = N3.frac (-742735658777147628596563686323216579499281225544410748639033156083954973673009008495625374393637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-742735658777147628596563686323216579499281225544410748639033156083954973673009008495625374393637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH2)) = N3.frac (2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH2)) = q11EdgeS000G027082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P00AtanDown ^ 2) 1 4 q11EdgeS000G027082P00AtanH2 q11EdgeS000G027082P00AtanH1 q11EdgeS000G027082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0cb04558fe3d0238 : q11EdgeS000G027082P00AtanH0 = N3.frac (8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanH0_exact : hsum (-q11EdgeS000G027082P00AtanDown ^ 2) 0 6 = q11EdgeS000G027082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge8 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (-606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082P00AtanH0 = N3.frac (8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cb04558fe3d0238
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082P00AtanH1 = N3.frac (2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bccbbb5e3ac5a6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-606817025514766511449 : Int) * (2466322290829873997537653506939509475786624442096389538540194023878579828302966826268025585037351643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1496606356482149042070056467426543906844720984263175262171557723445293386375391470761634765151017024146876872628998460707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH1) = N3.frac (-1496606356482149042070056467426543906844720984263175262171557723445293386375391470761634765151017024146876872628998460707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1496606356482149042070056467426543906844720984263175262171557723445293386375391470761634765151017024146876872628998460707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH1)) = N3.frac (8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082P00AtanDown ^ 2)) * q11EdgeS000G027082P00AtanH1)) = q11EdgeS000G027082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082P00AtanDown ^ 2) 0 5 q11EdgeS000G027082P00AtanH1 q11EdgeS000G027082P00AtanH0 q11EdgeS000G027082P00AtanH1_exact hBridge33
theorem q11EdgeS000G027082P00AtanP0_exact : (q11EdgeS000G027082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8c891a93e0252e38 : q11EdgeS000G027082P00AtanP1 = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanP1_exact : (q11EdgeS000G027082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G027082P00AtanP1 = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c891a93e0252e38
  have hBridge2 : q11EdgeS000G027082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge10 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (606817025514766511449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P00AtanP0 * (q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (606817025514766511449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (606817025514766511449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P00AtanP0 * (q11EdgeS000G027082P00AtanDown ^ 2)) = q11EdgeS000G027082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00AtanDown ^ 2) 0 q11EdgeS000G027082P00AtanP0 q11EdgeS000G027082P00AtanP1 q11EdgeS000G027082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa7bd7934325719d : q11EdgeS000G027082P00AtanP2 = N3.frac (368226902454588791359205799759373448079601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanP2_exact : (q11EdgeS000G027082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G027082P00AtanP2 = N3.frac (368226902454588791359205799759373448079601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa7bd7934325719d
  have hBridge2 : q11EdgeS000G027082P00AtanP1 = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c891a93e0252e38
  have hBridge3 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge10 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (606817025514766511449 : Int) * (606817025514766511449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (368226902454588791359205799759373448079601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P00AtanP1 * (q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (368226902454588791359205799759373448079601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368226902454588791359205799759373448079601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (368226902454588791359205799759373448079601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P00AtanP1 * (q11EdgeS000G027082P00AtanDown ^ 2)) = q11EdgeS000G027082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00AtanDown ^ 2) 1 q11EdgeS000G027082P00AtanP1 q11EdgeS000G027082P00AtanP2 q11EdgeS000G027082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f80f0435ed08cc2 : q11EdgeS000G027082P00AtanP3 = N3.frac (223446353662009645969158857042524396221036155512959535229851849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanP3_exact : (q11EdgeS000G027082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G027082P00AtanP3 = N3.frac (223446353662009645969158857042524396221036155512959535229851849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f80f0435ed08cc2
  have hBridge2 : q11EdgeS000G027082P00AtanP2 = N3.frac (368226902454588791359205799759373448079601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa7bd7934325719d
  have hBridge3 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge10 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368226902454588791359205799759373448079601 : Int) * (606817025514766511449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (223446353662009645969158857042524396221036155512959535229851849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P00AtanP2 * (q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (223446353662009645969158857042524396221036155512959535229851849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223446353662009645969158857042524396221036155512959535229851849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (223446353662009645969158857042524396221036155512959535229851849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P00AtanP2 * (q11EdgeS000G027082P00AtanDown ^ 2)) = q11EdgeS000G027082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00AtanDown ^ 2) 2 q11EdgeS000G027082P00AtanP2 q11EdgeS000G027082P00AtanP3 q11EdgeS000G027082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3a7f2caa6a1216e9 : q11EdgeS000G027082P00AtanP4 = N3.frac (135591051691301248858900410881076402089450791192989274595066219260700475674832319201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanP4_exact : (q11EdgeS000G027082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G027082P00AtanP4 = N3.frac (135591051691301248858900410881076402089450791192989274595066219260700475674832319201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a7f2caa6a1216e9
  have hBridge2 : q11EdgeS000G027082P00AtanP3 = N3.frac (223446353662009645969158857042524396221036155512959535229851849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f80f0435ed08cc2
  have hBridge3 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge10 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223446353662009645969158857042524396221036155512959535229851849 : Int) * (606817025514766511449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (135591051691301248858900410881076402089450791192989274595066219260700475674832319201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P00AtanP3 * (q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (135591051691301248858900410881076402089450791192989274595066219260700475674832319201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135591051691301248858900410881076402089450791192989274595066219260700475674832319201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (135591051691301248858900410881076402089450791192989274595066219260700475674832319201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P00AtanP3 * (q11EdgeS000G027082P00AtanDown ^ 2)) = q11EdgeS000G027082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00AtanDown ^ 2) 3 q11EdgeS000G027082P00AtanP3 q11EdgeS000G027082P00AtanP4 q11EdgeS000G027082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43e54b6b4a15126c : q11EdgeS000G027082P00AtanP5 = N3.frac (82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanP5_exact : (q11EdgeS000G027082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G027082P00AtanP5 = N3.frac (82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43e54b6b4a15126c
  have hBridge2 : q11EdgeS000G027082P00AtanP4 = N3.frac (135591051691301248858900410881076402089450791192989274595066219260700475674832319201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a7f2caa6a1216e9
  have hBridge3 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge10 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135591051691301248858900410881076402089450791192989274595066219260700475674832319201 : Int) * (606817025514766511449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P00AtanP4 * (q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P00AtanP4 * (q11EdgeS000G027082P00AtanDown ^ 2)) = q11EdgeS000G027082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00AtanDown ^ 2) 4 q11EdgeS000G027082P00AtanP4 q11EdgeS000G027082P00AtanP5 q11EdgeS000G027082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b33907d44128ff9b : q11EdgeS000G027082P00AtanP6 = N3.frac (49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanP6_exact : (q11EdgeS000G027082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G027082P00AtanP6 = N3.frac (49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b33907d44128ff9b
  have hBridge2 : q11EdgeS000G027082P00AtanP5 = N3.frac (82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43e54b6b4a15126c
  have hBridge3 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24633656357 : Int) * (24633656357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (606817025514766511449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082P00AtanDown ^ 2) = (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanDown) := pow_two q11EdgeS000G027082P00AtanDown
  have hBridge10 : (q11EdgeS000G027082P00AtanDown ^ 2) = N3.frac (606817025514766511449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82278958673734374874174767236565567656988732909248950693454184639151321861063131038629514068136789032249 : Int) * (606817025514766511449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082P00AtanP5 * (q11EdgeS000G027082P00AtanDown ^ 2)) = N3.frac (49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082P00AtanP5 * (q11EdgeS000G027082P00AtanDown ^ 2)) = q11EdgeS000G027082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082P00AtanDown ^ 2) 5 q11EdgeS000G027082P00AtanP5 q11EdgeS000G027082P00AtanP6 q11EdgeS000G027082P00AtanP5_exact hBridge19
def q11EdgeS000G027082P00AtanSeries : QI := ⟨((3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Rat) / (45045 * 2 ^ 520)), ((3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082P00AtanShifted : QI := ⟨((3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Rat) / (45045 * 2 ^ 520)), ((3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082P00AtanPositive : QI := ⟨((4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G027082P00AtanValue : QI := ⟨((851239645089 : Rat) / 549755813888), ((425619822545 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_582f62ac999b82b9 : q11EdgeS000G027082P00AtanSeries.lo = N3.frac (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76badb4066fd352c : q11EdgeS000G027082P00AtanSeries.hi = N3.frac (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanSeries_exact : atser q11EdgeS000G027082P00AtanRatio = q11EdgeS000G027082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082P00AtanRatio q11EdgeS000G027082P00AtanDown q11EdgeS000G027082P00AtanUp q11EdgeS000G027082P00AtanH0 q11EdgeS000G027082P00AtanP6 q11EdgeS000G027082P00AtanSeries
    q11EdgeS000G027082P00AtanDown_exact q11EdgeS000G027082P00AtanUp_exact q11EdgeS000G027082P00AtanH0_exact q11EdgeS000G027082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P00AtanDown = N3.frac (24633656357) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082P00AtanUp = N3.frac (12316828179) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G027082P00AtanH0 = N3.frac (8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cb04558fe3d0238
  have hBridge7 : q11EdgeS000G027082P00AtanP6 = N3.frac (49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b33907d44128ff9b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24633656357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24633656357 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24633656357 : Int) * (8945999221214656114115689874523009600645585851168996296696063112689898716901979347920959514350526568901257614012941066087133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (220372670585391462847054881310984267791715167206638401505416433192786730897298586909795859074220481540311863128724537972883660941354481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanH0) = N3.frac (220372670585391462847054881310984267791715167206638401505416433192786730897298586909795859074220481540311863128724537972883660941354481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24633656357 : Int) * (49928272964847891523516165523811932236158562737250517928166458351663723682954441372482760035130880628426810216692302488718801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1229915918714556500566310405847914039401700604232454541662720146128636828428902127256643746612307360919454248403654884714194813039067957 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanP6) = N3.frac (1229915918714556500566310405847914039401700604232454541662720146128636828428902127256643746612307360919454248403654884714194813039067957) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1229915918714556500566310405847914039401700604232454541662720146128636828428902127256643746612307360919454248403654884714194813039067957 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1229915918714556500566310405847914039401700604232454541662720146128636828428902127256643746612307360919454248403654884714194813039067957 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanP6) / (13 : Rat)) = N3.frac (1229915918714556500566310405847914039401700604232454541662720146128636828428902127256643746612307360919454248403654884714194813039067957) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((220372670585391462847054881310984267791715167206638401505416433192786730897298586909795859074220481540311863128724537972883660941354481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1229915918714556500566310405847914039401700604232454541662720146128636828428902127256643746612307360919454248403654884714194813039067957 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanH0) - ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanP6) / (13 : Rat))) = N3.frac (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((220372670585391462847054881310984267791715167206638401505416433192786730897298586909795859074220481540311863128724537972883660941354481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1229915918714556500566310405847914039401700604232454541662720146128636828428902127256643746612307360919454248403654884714194813039067957 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3463384748305417732004089132202532395649413436204627761467163893597599743887771615030326554478198640149257996937842495253494396868646141284977062240138638141533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanH0) + ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanP6) / (13 : Rat))) = N3.frac (3463384748305417732004089132202532395649413436204627761467163893597599743887771615030326554478198640149257996937842495253494396868646141284977062240138638141533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12316828179 : Int) * 1099511627776 - (24633656357 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082P00AtanUp - q11EdgeS000G027082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3463384748305417732004089132202532395649413436204627761467163893597599743887771615030326554478198640149257996937842495253494396868646141284977062240138638141533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanH0) + ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P00AtanUp - q11EdgeS000G027082P00AtanDown)) = N3.frac (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082P00AtanSeries.lo = N3.frac (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_582f62ac999b82b9
  have hBridge52 : q11EdgeS000G027082P00AtanSeries.hi = N3.frac (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76badb4066fd352c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanH0) - ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanP6) / (13 : Rat))) = q11EdgeS000G027082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanH0) + ((q11EdgeS000G027082P00AtanDown * q11EdgeS000G027082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G027082P00AtanUp - q11EdgeS000G027082P00AtanDown)) = q11EdgeS000G027082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ba6c7159b9ebf21b : q11EdgeS000G027082P00AtanShifted.lo = N3.frac (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4023a0dd350cd97 : q11EdgeS000G027082P00AtanShifted.hi = N3.frac (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanShifted_exact : atanS q11EdgeS000G027082P00AtanReduced = q11EdgeS000G027082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082P00AtanReduced q11EdgeS000G027082P00AtanRatio q11EdgeS000G027082P00AtanIndex q11EdgeS000G027082P00AtanSeries q11EdgeS000G027082P00AtanShifted
    q11EdgeS000G027082P00AtanIndex_exact q11EdgeS000G027082P00AtanRatio_exact q11EdgeS000G027082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P00AtanSeries.lo = N3.frac (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_582f62ac999b82b9
  have hBridge5 : q11EdgeS000G027082P00AtanSeries.hi = N3.frac (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76badb4066fd352c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082P00AtanSeries.lo) = N3.frac (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082P00AtanSeries.hi) = N3.frac (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082P00AtanShifted.lo = N3.frac (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba6c7159b9ebf21b
  have hBridge17 : q11EdgeS000G027082P00AtanShifted.hi = N3.frac (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4023a0dd350cd97
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082P00AtanSeries.lo) = q11EdgeS000G027082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082P00AtanSeries.hi) = q11EdgeS000G027082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_294a868e3fb79fc0 : q11EdgeS000G027082P00AtanPositive.lo = N3.frac (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83f1524aaea61f91 : q11EdgeS000G027082P00AtanPositive.hi = N3.frac (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082P00AtanPositive_exact : atanP q11EdgeS000G027082P00AtanMagnitude = q11EdgeS000G027082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082P00AtanMagnitude q11EdgeS000G027082P00AtanReduced q11EdgeS000G027082P00AtanShifted q11EdgeS000G027082P00AtanPositive
    q11EdgeS000G027082P00AtanReduced_exact q11EdgeS000G027082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P00AtanMagnitude = N3.frac (224606448462938181573) (5032123287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt7 : (1 : Int) * 5032123287500000000 < (224606448462938181573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219574325175438181572 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082P00AtanShifted.lo = N3.frac (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba6c7159b9ebf21b
  have hBridge24 : q11EdgeS000G027082P00AtanShifted.hi = N3.frac (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4023a0dd350cd97
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3463384748446036895453073002265116442865446612447073364803507519088050469134096485005462896836517828561752992778736899365858158196971595349450603051760479119453 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P00AtanShifted.hi) = N3.frac (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3463384748305417731995565814885840519100488905092101717174110108410268833914048964417655101257186348407369455773819205242322578927208812933907692185777897199523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P00AtanShifted.lo) = N3.frac (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082P00AtanPositive.lo = N3.frac (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294a868e3fb79fc0
  have hBridge46 : q11EdgeS000G027082P00AtanPositive.hi = N3.frac (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83f1524aaea61f91
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082P00AtanShifted.hi) = q11EdgeS000G027082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082P00AtanShifted.lo) = q11EdgeS000G027082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082P00AtanValue_exact : atanI q11EdgeS000G027082P00AtanArgument = q11EdgeS000G027082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082P00AtanArgument q11EdgeS000G027082P00AtanMagnitude q11EdgeS000G027082P00AtanPositive q11EdgeS000G027082P00AtanValue
    q11EdgeS000G027082P00AtanMagnitude_exact q11EdgeS000G027082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P00AtanArgument = N3.frac (224606448462938181573) (5032123287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5032123287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032123287499999999 rfl
  have hInt7 : (0 : Int) * 5032123287500000000 ≤ (224606448462938181573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224606448462938181573 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082P00AtanPositive.lo = N3.frac (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294a868e3fb79fc0
  have hBridge10 : q11EdgeS000G027082P00AtanPositive.hi = N3.frac (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83f1524aaea61f91
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702479290178 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2635742020072833050050091721254162823538713432293733690122284419177063517033470805263615912422220797358545282519195955706934343065162302564828168066704226240112748749737951232 rfl
  have hInt13 : (4566215774043577258929830217686858445756281334124903962303807924092151862745851148907694873911229190181029956859522078778784693529168487956744038486685198928499897612200686807 : Int) * 1099511627776 < ((1702479290178 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 313255578580801160644790876617821252693259386986463378723212774340743420147500501230722113754186257818688531211322912265269483357025848036915502438564612159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G027082P00AtanPositive.lo) = N3.frac (1702479290178) 1099511627776 := root129_rdn_cert (1702479290178 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702479290180 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2635742036463865719639304229233521172552879847329237542766885123351070340274140345624913298414766192594664082279740952661102000992173925604834792306196866745878453218101428223 rfl
  have hInt17 : (4566215774046259356636254343622999158690648647721467779162274104767947791999152417235128265049681720514053701147754991704427019123809904898219874491697723961902788633184062249 : Int) * 1099511627776 ≤ (1702479290180 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 313255562189768491055578368638462903679092971950959526078612070166736596906830960869424727761640862582569731450777915311101825430014224996908878199071971654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G027082P00AtanPositive.hi) = N3.frac (1702479290180) 1099511627776 := root129_rup_cert (1702479290180 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082P00AtanValue.lo = N3.frac (851239645089) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G027082P00AtanValue.hi = N3.frac (425619822545) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702479290178 : Int) * 549755813888 = (851239645089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082P00AtanPositive.lo) = q11EdgeS000G027082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702479290180 : Int) * 274877906944 = (425619822545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082P00AtanPositive.hi) = q11EdgeS000G027082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082P00 : EV := ⟨⟨((-233591907333 : Rat) / 549755813888), ((-467183814663 : Rat) / 1099511627776)⟩, ⟨((1689209549089 : Rat) / 2199023255552), ((844604774545 : Rat) / 1099511627776)⟩, ⟨((851239645089 : Rat) / 549755813888), ((425619822545 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G027082P00AtU_exact : edge q11EdgeS000G027082P00U q11EdgeS000G027082Y = q11EdgeS000G027082P00 := by
  refine q11Edge082_exact q11EdgeS000G027082P00U q11EdgeS000G027082Y q11EdgeS000G027082P00LogArgument q11EdgeS000G027082P00AtanArgument q11EdgeS000G027082P00LogValue q11EdgeS000G027082P00AtanValue q11EdgeS000G027082P00
    q11EdgeS000G027082P00LogArgument_exact q11EdgeS000G027082P00AtanArgument_exact q11EdgeS000G027082P00LogValue_exact q11EdgeS000G027082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082P00U = N3.frac (673819345388814544719) (312639066994466405000) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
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
  have hInt17 : 0 < (312639066994466405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312639066994466404999 rfl
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (673819345388814544719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673819345388814544719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082P00LogValue.lo = N3.frac (1689209549089) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082P00LogValue.hi = N3.frac (844604774545) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689209549089 : Int) * (2199023255552 : Int) = (1689209549089 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.lo) = N3.frac (1689209549089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844604774545 : Int) * (1099511627776 : Int) = (844604774545 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.hi) = N3.frac (844604774545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082P00AtanValue.lo = N3.frac (851239645089) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G027082P00AtanValue.hi = N3.frac (425619822545) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689209549089 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509813706463 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509813706463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673819345388814544719 : Int) * (-509813706463 : Int) * (687500578914911345892193730560000 : Int) = (-343522337959143910904917252818897 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.lo) - (1 : Rat))) = N3.frac (-343522337959143910904917252818897) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (851239645089 : Int) * (1074219654554548977956552704 : Int) = (80316428274292348314140625 : Int) * 62527813398893281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082P00AtanValue.lo) = N3.frac (80316428274292348314140625) (1074219654554548977956552704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074219654554548977956552704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-343522337959143910904917252818897 : Int) * 1074219654554548977956552704 + (80316428274292348314140625 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (-292119823863596807983867252818897 : Int) * 687500578914911345892193730560000 * 1074219654554548977956552704 := rfl
  have hBridge57 : ((q11EdgeS000G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P00AtanValue.lo)) = N3.frac (-292119823863596807983867252818897) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844604774545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254906853231 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254906853231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673819345388814544719 : Int) * (-254906853231 : Int) * (343750289457455672946096865280000 : Int) = (-171761168979235045779764219137089 : Int) * 312639066994466405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.hi) - (1 : Rat))) = N3.frac (-171761168979235045779764219137089) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537109827277274488978276352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (425619822545 : Int) * (537109827277274488978276352 : Int) = (40158214137193350312890625 : Int) * 62527813398893281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082P00AtanValue.hi) = N3.frac (40158214137193350312890625) (537109827277274488978276352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537109827277274488978276352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-171761168979235045779764219137089 : Int) * 537109827277274488978276352 + (40158214137193350312890625 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (-146059911931431301579514219137089 : Int) * 343750289457455672946096865280000 * 537109827277274488978276352 := rfl
  have hBridge77 : ((q11EdgeS000G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P00AtanValue.hi)) = N3.frac (-146059911931431301579514219137089) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-467183814666 : Int) * 687500578914911345892193730560000 ≤ (-292119823863596807983867252818897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649913866619660339703415390076928 rfl
  have hInt80 : (-292119823863596807983867252818897 : Int) * 1099511627776 < ((-467183814666 : Int)+1) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37586712295251006188778340483071 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P00AtanValue.lo))) = N3.frac (-467183814666) 1099511627776 := root129_rdn_cert (-467183814666 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-467183814663 : Int)-1) * 343750289457455672946096865280000 < (-146059911931431301579514219137089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41089725434677792404599981735935 rfl
  have hInt84 : (-146059911931431301579514219137089 : Int) * 1099511627776 ≤ (-467183814663 : Int) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302660564022777880541496883544064 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P00AtanValue.hi))) = N3.frac (-467183814663) 1099511627776 := root129_rup_cert (-467183814663 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082P00.g.lo = N3.frac (-233591907333) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-467183814666 : Int) * 549755813888 = (-233591907333 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P00AtanValue.lo))) = q11EdgeS000G027082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082P00.g.hi = N3.frac (-467183814663) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-467183814663 : Int) * 1099511627776 = (-467183814663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082P00AtanValue.hi))) = q11EdgeS000G027082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082P00.l.lo = N3.frac (1689209549089) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689209549089 : Int) * 2199023255552 = (1689209549089 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.lo) = q11EdgeS000G027082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082P00.l.hi = N3.frac (844604774545) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844604774545 : Int) * 1099511627776 = (844604774545 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082P00LogValue.hi) = q11EdgeS000G027082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082P00.a.lo = N3.frac (851239645089) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851239645089 : Int) * 549755813888 = (851239645089 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G027082P00AtanValue.lo = q11EdgeS000G027082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082P00.a.hi = N3.frac (425619822545) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425619822545 : Int) * 274877906944 = (425619822545 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G027082P00AtanValue.hi = q11EdgeS000G027082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082P00_exact : edge (q11EdgeS000G027082X - pinnedEdge 0) q11EdgeS000G027082Y = q11EdgeS000G027082P00 := by
  rw [q11EdgeS000G027082P00U_exact]
  exact q11EdgeS000G027082P00AtU_exact

end Li2Lean.P0.Q11Data
end
