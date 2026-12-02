/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082P00U : Rat := ((165263593475969629479 : Rat) / 86133886866642605000)
def q11EdgeS004G010082P00LogArgument : Rat := ((30593258736196839360992666780376545811441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082P00AtanArgument : Rat := ((55087864491989876493 : Rat) / 19093929831250000000)
theorem q11EdgeS004G010082P00U_exact : q11EdgeS004G010082X - pinnedEdge 0 = q11EdgeS004G010082P00U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (8 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (165263593475969629479 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 0) = N3.frac (165263593475969629479) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P00U = N3.frac (165263593475969629479) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (165263593475969629479 : Int) * 86133886866642605000 = (165263593475969629479 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 0) = q11EdgeS004G010082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P00LogArgument_exact : q11EdgeS004G010082P00U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P00LogArgument := by
  have hBridge1 : q11EdgeS004G010082P00U = N3.frac (165263593475969629479) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165263593475969629479 : Int) * (165263593475969629479 : Int) * (7419046466755587434695464801186025000000 : Int) = (27312055328590551479703604280376545811441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082P00U * q11EdgeS004G010082P00U) = N3.frac (27312055328590551479703604280376545811441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00U ^ 2) = (q11EdgeS004G010082P00U * q11EdgeS004G010082P00U) := pow_two q11EdgeS004G010082P00U
  have hBridge8 : (q11EdgeS004G010082P00U ^ 2) = N3.frac (27312055328590551479703604280376545811441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((27312055328590551479703604280376545811441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (30593258736196839360992666780376545811441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P00U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (30593258736196839360992666780376545811441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P00LogArgument = N3.frac (30593258736196839360992666780376545811441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30593258736196839360992666780376545811441 : Int) * 7419046466755587434695464801186025000000 = (30593258736196839360992666780376545811441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082P00U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P00AtanArgument_exact : q11EdgeS004G010082P00U / q11EdgeS004G010082Y = q11EdgeS004G010082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P00U = N3.frac (165263593475969629479) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165263593475969629479 : Int) * 17226777373328521 * (19093929831250000000 : Int) = (55087864491989876493 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P00U / q11EdgeS004G010082Y) = N3.frac (55087864491989876493) (19093929831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P00AtanArgument = N3.frac (55087864491989876493) (19093929831250000000) := rfl
  have hInt10 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55087864491989876493 : Int) * 19093929831250000000 = (55087864491989876493 : Int) * 19093929831250000000 := rfl
  have hBridge13 : (q11EdgeS004G010082P00U / q11EdgeS004G010082Y) = q11EdgeS004G010082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P00LogK : Int := 2
def q11EdgeS004G010082P00LogDown : Rat := ((1133489453891 : Rat) / 1099511627776)
def q11EdgeS004G010082P00LogUp : Rat := ((283372363473 : Rat) / 274877906944)
def q11EdgeS004G010082P00LogY : Rat := ((33977826115 : Rat) / 2233001081667)
theorem q11EdgeS004G010082P00LogK_exact : logRed q11EdgeS004G010082P00LogArgument = q11EdgeS004G010082P00LogK := by
  have hBridge1 : q11EdgeS004G010082P00LogArgument = N3.frac (30593258736196839360992666780376545811441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2048211362255266635866962853196024361839 : Int) * 30593258736196839360992666780376545811441 + (8446026107624037906307402005152030801698 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P00LogArgument.num = (30593258736196839360992666780376545811441 : Int) ∧ q11EdgeS004G010082P00LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (-2048211362255266635866962853196024361839) (8446026107624037906307402005152030801698) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 30593258736196839360992666780376545811441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30593258736196839360992666780376545811441 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30593258736196839360992666780376545811441 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30593258736196839360992666780376545811441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (30593258736196839360992666780376545811441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P00LogArgument / pow2z (2 : Int)) = N3.frac (30593258736196839360992666780376545811441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29676185867022349738781859204744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29676185867022349738781859204744099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (30593258736196839360992666780376545811441 : Int) * 3 ≤ (4 : Int) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26924967259498880872149436477846762565677 rfl
  have hBridge42 : (q11EdgeS004G010082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29676185867022349738781859204744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29676185867022349738781859204744099999999 rfl
  have hInt45 : (2 : Int) * 29676185867022349738781859204744100000000 ≤ (30593258736196839360992666780376545811441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32427404474545818605414281931641437434323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30593258736196839360992666780376545811441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G010082P00LogDown_exact : rdn (q11EdgeS004G010082P00LogArgument / pow2z q11EdgeS004G010082P00LogK) = q11EdgeS004G010082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogArgument = N3.frac (30593258736196839360992666780376545811441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30593258736196839360992666780376545811441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (30593258736196839360992666780376545811441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P00LogArgument / pow2z q11EdgeS004G010082P00LogK) = N3.frac (30593258736196839360992666780376545811441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29676185867022349738781859204744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133489453891 : Int) * 29676185867022349738781859204744100000000 ≤ (30593258736196839360992666780376545811441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29143865647978637327935513945435574185216 rfl
  have hInt18 : (30593258736196839360992666780376545811441 : Int) * 1099511627776 < ((1133489453891 : Int)+1) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 532320219043712410846345259308525814783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P00LogArgument / pow2z q11EdgeS004G010082P00LogK)) = N3.frac (1133489453891) 1099511627776 := root129_rdn_cert (1133489453891 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P00LogDown = N3.frac (1133489453891) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133489453891 : Int) * 1099511627776 = (1133489453891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P00LogArgument / pow2z q11EdgeS004G010082P00LogK)) = q11EdgeS004G010082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P00LogUp_exact : rup (q11EdgeS004G010082P00LogArgument / pow2z q11EdgeS004G010082P00LogK) = q11EdgeS004G010082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogArgument = N3.frac (30593258736196839360992666780376545811441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30593258736196839360992666780376545811441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (30593258736196839360992666780376545811441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P00LogArgument / pow2z q11EdgeS004G010082P00LogK) = N3.frac (30593258736196839360992666780376545811441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29676185867022349738781859204744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133489453892 : Int)-1) * 29676185867022349738781859204744100000000 < (30593258736196839360992666780376545811441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29143865647978637327935513945435574185215 rfl
  have hInt18 : (30593258736196839360992666780376545811441 : Int) * 1099511627776 ≤ (1133489453892 : Int) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532320219043712410846345259308525814784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P00LogArgument / pow2z q11EdgeS004G010082P00LogK)) = N3.frac (1133489453892) 1099511627776 := root129_rup_cert (1133489453892 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P00LogUp = N3.frac (283372363473) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133489453892 : Int) * 274877906944 = (283372363473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P00LogArgument / pow2z q11EdgeS004G010082P00LogK)) = q11EdgeS004G010082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P00LogY_exact : logCoordinate q11EdgeS004G010082P00LogDown = q11EdgeS004G010082P00LogY := by
  have hBridge1 : q11EdgeS004G010082P00LogDown = N3.frac (1133489453891) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1133489453891 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (33977826115 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P00LogDown - (1 : Rat)) = N3.frac (33977826115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1133489453891 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233001081667 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P00LogDown + (1 : Rat)) = N3.frac (2233001081667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33977826115 : Int) * 1099511627776 * (2233001081667 : Int) = (33977826115 : Int) * 1099511627776 * (2233001081667 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P00LogDown - (1 : Rat)) / (q11EdgeS004G010082P00LogDown + (1 : Rat))) = N3.frac (33977826115) (2233001081667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P00LogDown = ((q11EdgeS004G010082P00LogDown - (1 : Rat)) / (q11EdgeS004G010082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P00LogDown = N3.frac (33977826115) (2233001081667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt23 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33977826115 : Int) * 2233001081667 = (33977826115 : Int) * 2233001081667 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P00LogDown = q11EdgeS004G010082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P00LogH0 : Rat := ((26373700583516997030571803020332327681191416525967895939015784337330129432956582019519102084327990050967482614484045702393372 : Rat) / 26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397)
def q11EdgeS004G010082P00LogH1 : Rat := ((1763188588993939787830598383036134305566853739147072695543737798414538624919491247913527389069891831 : Rat) / 5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573)
def q11EdgeS004G010082P00LogH2 : Rat := ((1060849185788383757026080534407609477121327020980892358165890172356930024032 : Rat) / 5303368695229888148749326022270237067659974024214538971496230414658297800785)
def q11EdgeS004G010082P00LogH3 : Rat := ((30393738712238042354009128905980808301029458469359 : Rat) / 212717857200875417809184960819729272896378140671413)
def q11EdgeS004G010082P00LogH4 : Rat := ((677279291012264476820084 : Rat) / 6094359126442879115387531)
def q11EdgeS004G010082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P00LogP1 : Rat := ((1154492667501175993225 : Rat) / 4986293830725992003498889)
def q11EdgeS004G010082P00LogP2 : Rat := ((1332853319313980907360585738335065245900625 : Rat) / 24863126166336087795878761654254070858018224234321)
def q11EdgeS004G010082P00LogP3 : Rat := ((1538769384002594514256225016607741885986669655676299594023265625 : Rat) / 123974852615763619061672556364758788594648743423197014918093698004999169369)
def q11EdgeS004G010082P00LogP4 : Rat := ((1776497970806296750054960472434891217637837337163506680788475399582946298367375390625 : Rat) / 618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041)
def q11EdgeS004G010082P00LogP5 : Rat := ((2050953881126587810345426540193821933816256107638547808769714291896493544239390822368929604207906728515625 : Rat) / 3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449)
def q11EdgeS004G010082P00LogP6 : Rat := ((2367811217143724174207667905445995257912541093351818501150275149036408245377919517901005969266938503260252651483853789306640625 : Rat) / 15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161)
theorem q11EdgeS004G010082P00LogH6_exact : hsum (q11EdgeS004G010082P00LogY ^ 2) 6 0 = q11EdgeS004G010082P00LogH6 := by
  have hBridge1 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt2 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge6 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge8 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P00LogH5_exact : hsum (q11EdgeS004G010082P00LogY ^ 2) 5 1 = q11EdgeS004G010082P00LogH5 := by
  have hBridge1 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt2 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge6 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge8 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154492667501175993225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4986293830725992003498889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH6)) = q11EdgeS004G010082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 5 0 q11EdgeS004G010082P00LogH6 q11EdgeS004G010082P00LogH5 q11EdgeS004G010082P00LogH6_exact hBridge32
theorem q11EdgeS004G010082P00LogH4_exact : hsum (q11EdgeS004G010082P00LogY ^ 2) 4 2 = q11EdgeS004G010082P00LogH4 := by
  have hBridge1 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt2 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge6 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge8 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogH4 = N3.frac (677279291012264476820084) (6094359126442879115387531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54849232137985912038487779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154492667501175993225 : Int) * (1 : Int) * (54849232137985912038487779 : Int) = (1154492667501175993225 : Int) * 4986293830725992003498889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH5) = N3.frac (1154492667501175993225) (54849232137985912038487779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54849232137985912038487779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6094359126442879115387531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54849232137985912038487779 + (1154492667501175993225 : Int) * 9) * (6094359126442879115387531 : Int) = (677279291012264476820084 : Int) * 9 * 54849232137985912038487779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH5)) = N3.frac (677279291012264476820084) (6094359126442879115387531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6094359126442879115387531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6094359126442879115387531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (677279291012264476820084 : Int) * 6094359126442879115387531 = (677279291012264476820084 : Int) * 6094359126442879115387531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH5)) = q11EdgeS004G010082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 4 1 q11EdgeS004G010082P00LogH5 q11EdgeS004G010082P00LogH4 q11EdgeS004G010082P00LogH5_exact hBridge32
theorem q11EdgeS004G010082P00LogH3_exact : hsum (q11EdgeS004G010082P00LogY ^ 2) 3 3 = q11EdgeS004G010082P00LogH3 := by
  have hBridge1 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt2 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge6 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge8 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogH3 = N3.frac (30393738712238042354009128905980808301029458469359) (212717857200875417809184960819729272896378140671413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P00LogH4 = N3.frac (677279291012264476820084) (6094359126442879115387531) := rfl
  have hInt19 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6094359126442879115387531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30388265314410773972740708688532753270911162953059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154492667501175993225 : Int) * (677279291012264476820084 : Int) * (30388265314410773972740708688532753270911162953059 : Int) = (781913975324054466917173921150718588327930900 : Int) * 4986293830725992003498889 * 6094359126442879115387531 := rfl
  have hBridge23 : ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH4) = N3.frac (781913975324054466917173921150718588327930900) (30388265314410773972740708688532753270911162953059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30388265314410773972740708688532753270911162953059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212717857200875417809184960819729272896378140671413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30388265314410773972740708688532753270911162953059 + (781913975324054466917173921150718588327930900 : Int) * 7) * (212717857200875417809184960819729272896378140671413 : Int) = (30393738712238042354009128905980808301029458469359 : Int) * 7 * 30388265314410773972740708688532753270911162953059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH4)) = N3.frac (30393738712238042354009128905980808301029458469359) (212717857200875417809184960819729272896378140671413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212717857200875417809184960819729272896378140671413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212717857200875417809184960819729272896378140671413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30393738712238042354009128905980808301029458469359 : Int) * 212717857200875417809184960819729272896378140671413 = (30393738712238042354009128905980808301029458469359 : Int) * 212717857200875417809184960819729272896378140671413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH4)) = q11EdgeS004G010082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 3 2 q11EdgeS004G010082P00LogH4 q11EdgeS004G010082P00LogH3 q11EdgeS004G010082P00LogH4_exact hBridge32
theorem q11EdgeS004G010082P00LogH2_exact : hsum (q11EdgeS004G010082P00LogY ^ 2) 2 4 = q11EdgeS004G010082P00LogH2 := by
  have hBridge1 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt2 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge6 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge8 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogH2 = N3.frac (1060849185788383757026080534407609477121327020980892358165890172356930024032) (5303368695229888148749326022270237067659974024214538971496230414658297800785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P00LogH3 = N3.frac (30393738712238042354009128905980808301029458469359) (212717857200875417809184960819729272896378140671413) := rfl
  have hInt19 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212717857200875417809184960819729272896378140671413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1060673739045977629749865204454047413531994804842907794299246082931659560157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154492667501175993225 : Int) * (30393738712238042354009128905980808301029458469359 : Int) * (1060673739045977629749865204454047413531994804842907794299246082931659560157 : Int) = (35089348481225455243065990712412717866443227596912773328817885054092775 : Int) * 4986293830725992003498889 * 212717857200875417809184960819729272896378140671413 := rfl
  have hBridge23 : ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH3) = N3.frac (35089348481225455243065990712412717866443227596912773328817885054092775) (1060673739045977629749865204454047413531994804842907794299246082931659560157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1060673739045977629749865204454047413531994804842907794299246082931659560157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5303368695229888148749326022270237067659974024214538971496230414658297800785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1060673739045977629749865204454047413531994804842907794299246082931659560157 + (35089348481225455243065990712412717866443227596912773328817885054092775 : Int) * 5) * (5303368695229888148749326022270237067659974024214538971496230414658297800785 : Int) = (1060849185788383757026080534407609477121327020980892358165890172356930024032 : Int) * 5 * 1060673739045977629749865204454047413531994804842907794299246082931659560157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH3)) = N3.frac (1060849185788383757026080534407609477121327020980892358165890172356930024032) (5303368695229888148749326022270237067659974024214538971496230414658297800785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5303368695229888148749326022270237067659974024214538971496230414658297800785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5303368695229888148749326022270237067659974024214538971496230414658297800785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1060849185788383757026080534407609477121327020980892358165890172356930024032 : Int) * 5303368695229888148749326022270237067659974024214538971496230414658297800785 = (1060849185788383757026080534407609477121327020980892358165890172356930024032 : Int) * 5303368695229888148749326022270237067659974024214538971496230414658297800785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH3)) = q11EdgeS004G010082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 2 3 q11EdgeS004G010082P00LogH3 q11EdgeS004G010082P00LogH2 q11EdgeS004G010082P00LogH3_exact hBridge32
theorem q11EdgeS004G010082P00LogH1_exact : hsum (q11EdgeS004G010082P00LogY ^ 2) 1 5 = q11EdgeS004G010082P00LogH1 := by
  have hBridge1 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt2 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge6 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge8 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogH1 = N3.frac (1763188588993939787830598383036134305566853739147072695543737798414538624919491247913527389069891831) (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P00LogH2 = N3.frac (1060849185788383757026080534407609477121327020980892358165890172356930024032) (5303368695229888148749326022270237067659974024214538971496230414658297800785) := rfl
  have hInt19 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5303368695229888148749326022270237067659974024214538971496230414658297800785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154492667501175993225 : Int) * (1060849185788383757026080534407609477121327020980892358165890172356930024032 : Int) * (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 : Int) = (244948521263456361123589097764005862879369756345119871637797382972808853164865723470012143836640 : Int) * 4986293830725992003498889 * 5303368695229888148749326022270237067659974024214538971496230414658297800785 := rfl
  have hBridge23 : ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH2) = N3.frac (244948521263456361123589097764005862879369756345119871637797382972808853164865723470012143836640) (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 + (244948521263456361123589097764005862879369756345119871637797382972808853164865723470012143836640 : Int) * 3) * (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 : Int) = (1763188588993939787830598383036134305566853739147072695543737798414538624919491247913527389069891831 : Int) * 3 * 5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH2)) = N3.frac (1763188588993939787830598383036134305566853739147072695543737798414538624919491247913527389069891831) (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1763188588993939787830598383036134305566853739147072695543737798414538624919491247913527389069891831 : Int) * 5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 = (1763188588993939787830598383036134305566853739147072695543737798414538624919491247913527389069891831 : Int) * 5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH2)) = q11EdgeS004G010082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 1 4 q11EdgeS004G010082P00LogH2 q11EdgeS004G010082P00LogH1 q11EdgeS004G010082P00LogH2_exact hBridge32
theorem q11EdgeS004G010082P00LogH0_exact : hsum (q11EdgeS004G010082P00LogY ^ 2) 0 6 = q11EdgeS004G010082P00LogH0 := by
  have hBridge1 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt2 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge6 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge8 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P00LogH0 = N3.frac (26373700583516997030571803020332327681191416525967895939015784337330129432956582019519102084327990050967482614484045702393372) (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P00LogH1 = N3.frac (1763188588993939787830598383036134305566853739147072695543737798414538624919491247913527389069891831) (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573) := rfl
  have hInt19 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154492667501175993225 : Int) * (1763188588993939787830598383036134305566853739147072695543737798414538624919491247913527389069891831 : Int) * (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 : Int) = (2035588297415248184821985748109120164468283521763789830876508088580719891207197336710998182619602867503047324344738844975 : Int) * 4986293830725992003498889 * 5288830921418028994408424381815110899111923108172182727016300003094697448198979146570172130778165573 := rfl
  have hBridge23 : ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH1) = N3.frac (2035588297415248184821985748109120164468283521763789830876508088580719891207197336710998182619602867503047324344738844975) (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 + (2035588297415248184821985748109120164468283521763789830876508088580719891207197336710998182619602867503047324344738844975 : Int) * 1) * (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 : Int) = (26373700583516997030571803020332327681191416525967895939015784337330129432956582019519102084327990050967482614484045702393372 : Int) * 1 * 26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH1)) = N3.frac (26373700583516997030571803020332327681191416525967895939015784337330129432956582019519102084327990050967482614484045702393372) (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26373700583516997030571803020332327681191416525967895939015784337330129432956582019519102084327990050967482614484045702393372 : Int) * 26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 = (26373700583516997030571803020332327681191416525967895939015784337330129432956582019519102084327990050967482614484045702393372 : Int) * 26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P00LogY ^ 2) * q11EdgeS004G010082P00LogH1)) = q11EdgeS004G010082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 0 5 q11EdgeS004G010082P00LogH1 q11EdgeS004G010082P00LogH0 q11EdgeS004G010082P00LogH1_exact hBridge32
theorem q11EdgeS004G010082P00LogP0_exact : (q11EdgeS004G010082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P00LogP0 := by
  have hBridge1 : q11EdgeS004G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P00LogP1_exact : (q11EdgeS004G010082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P00LogP1 := by
  have hBridge1 : q11EdgeS004G010082P00LogP1 = N3.frac (1154492667501175993225) (4986293830725992003498889) := rfl
  have hBridge2 : q11EdgeS004G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt4 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge8 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge10 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1154492667501175993225 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 1 * 4986293830725992003498889 := rfl
  have hBridge15 : (q11EdgeS004G010082P00LogP0 * (q11EdgeS004G010082P00LogY ^ 2)) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1154492667501175993225 : Int) * 4986293830725992003498889 = (1154492667501175993225 : Int) * 4986293830725992003498889 := rfl
  have hBridge19 : (q11EdgeS004G010082P00LogP0 * (q11EdgeS004G010082P00LogY ^ 2)) = q11EdgeS004G010082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 0 q11EdgeS004G010082P00LogP0 q11EdgeS004G010082P00LogP1 q11EdgeS004G010082P00LogP0_exact hBridge19
theorem q11EdgeS004G010082P00LogP2_exact : (q11EdgeS004G010082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P00LogP2 := by
  have hBridge1 : q11EdgeS004G010082P00LogP2 = N3.frac (1332853319313980907360585738335065245900625) (24863126166336087795878761654254070858018224234321) := rfl
  have hBridge2 : q11EdgeS004G010082P00LogP1 = N3.frac (1154492667501175993225) (4986293830725992003498889) := rfl
  have hBridge3 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt4 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge8 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge10 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge9.trans hBridge8
  have hInt11 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24863126166336087795878761654254070858018224234321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1154492667501175993225 : Int) * (1154492667501175993225 : Int) * (24863126166336087795878761654254070858018224234321 : Int) = (1332853319313980907360585738335065245900625 : Int) * 4986293830725992003498889 * 4986293830725992003498889 := rfl
  have hBridge15 : (q11EdgeS004G010082P00LogP1 * (q11EdgeS004G010082P00LogY ^ 2)) = N3.frac (1332853319313980907360585738335065245900625) (24863126166336087795878761654254070858018224234321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24863126166336087795878761654254070858018224234321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24863126166336087795878761654254070858018224234321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1332853319313980907360585738335065245900625 : Int) * 24863126166336087795878761654254070858018224234321 = (1332853319313980907360585738335065245900625 : Int) * 24863126166336087795878761654254070858018224234321 := rfl
  have hBridge19 : (q11EdgeS004G010082P00LogP1 * (q11EdgeS004G010082P00LogY ^ 2)) = q11EdgeS004G010082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 1 q11EdgeS004G010082P00LogP1 q11EdgeS004G010082P00LogP2 q11EdgeS004G010082P00LogP1_exact hBridge19
theorem q11EdgeS004G010082P00LogP3_exact : (q11EdgeS004G010082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P00LogP3 := by
  have hBridge1 : q11EdgeS004G010082P00LogP3 = N3.frac (1538769384002594514256225016607741885986669655676299594023265625) (123974852615763619061672556364758788594648743423197014918093698004999169369) := rfl
  have hBridge2 : q11EdgeS004G010082P00LogP2 = N3.frac (1332853319313980907360585738335065245900625) (24863126166336087795878761654254070858018224234321) := rfl
  have hBridge3 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt4 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge8 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge10 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge9.trans hBridge8
  have hInt11 : (24863126166336087795878761654254070858018224234321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123974852615763619061672556364758788594648743423197014918093698004999169369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1332853319313980907360585738335065245900625 : Int) * (1154492667501175993225 : Int) * (123974852615763619061672556364758788594648743423197014918093698004999169369 : Int) = (1538769384002594514256225016607741885986669655676299594023265625 : Int) * 24863126166336087795878761654254070858018224234321 * 4986293830725992003498889 := rfl
  have hBridge15 : (q11EdgeS004G010082P00LogP2 * (q11EdgeS004G010082P00LogY ^ 2)) = N3.frac (1538769384002594514256225016607741885986669655676299594023265625) (123974852615763619061672556364758788594648743423197014918093698004999169369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123974852615763619061672556364758788594648743423197014918093698004999169369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123974852615763619061672556364758788594648743423197014918093698004999169369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1538769384002594514256225016607741885986669655676299594023265625 : Int) * 123974852615763619061672556364758788594648743423197014918093698004999169369 = (1538769384002594514256225016607741885986669655676299594023265625 : Int) * 123974852615763619061672556364758788594648743423197014918093698004999169369 := rfl
  have hBridge19 : (q11EdgeS004G010082P00LogP2 * (q11EdgeS004G010082P00LogY ^ 2)) = q11EdgeS004G010082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 2 q11EdgeS004G010082P00LogP2 q11EdgeS004G010082P00LogP3 q11EdgeS004G010082P00LogP2_exact hBridge19
theorem q11EdgeS004G010082P00LogP4_exact : (q11EdgeS004G010082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P00LogP4 := by
  have hBridge1 : q11EdgeS004G010082P00LogP4 = N3.frac (1776497970806296750054960472434891217637837337163506680788475399582946298367375390625) (618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041) := rfl
  have hBridge2 : q11EdgeS004G010082P00LogP3 = N3.frac (1538769384002594514256225016607741885986669655676299594023265625) (123974852615763619061672556364758788594648743423197014918093698004999169369) := rfl
  have hBridge3 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt4 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge8 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge10 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge9.trans hBridge8
  have hInt11 : (123974852615763619061672556364758788594648743423197014918093698004999169369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1538769384002594514256225016607741885986669655676299594023265625 : Int) * (1154492667501175993225 : Int) * (618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041 : Int) = (1776497970806296750054960472434891217637837337163506680788475399582946298367375390625 : Int) * 123974852615763619061672556364758788594648743423197014918093698004999169369 * 4986293830725992003498889 := rfl
  have hBridge15 : (q11EdgeS004G010082P00LogP3 * (q11EdgeS004G010082P00LogY ^ 2)) = N3.frac (1776497970806296750054960472434891217637837337163506680788475399582946298367375390625) (618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1776497970806296750054960472434891217637837337163506680788475399582946298367375390625 : Int) * 618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041 = (1776497970806296750054960472434891217637837337163506680788475399582946298367375390625 : Int) * 618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041 := rfl
  have hBridge19 : (q11EdgeS004G010082P00LogP3 * (q11EdgeS004G010082P00LogY ^ 2)) = q11EdgeS004G010082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 3 q11EdgeS004G010082P00LogP3 q11EdgeS004G010082P00LogP4 q11EdgeS004G010082P00LogP3_exact hBridge19
theorem q11EdgeS004G010082P00LogP5_exact : (q11EdgeS004G010082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P00LogP5 := by
  have hBridge1 : q11EdgeS004G010082P00LogP5 = N3.frac (2050953881126587810345426540193821933816256107638547808769714291896493544239390822368929604207906728515625) (3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449) := rfl
  have hBridge2 : q11EdgeS004G010082P00LogP4 = N3.frac (1776497970806296750054960472434891217637837337163506680788475399582946298367375390625) (618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041) := rfl
  have hBridge3 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt4 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge8 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge10 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge9.trans hBridge8
  have hInt11 : (618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1776497970806296750054960472434891217637837337163506680788475399582946298367375390625 : Int) * (1154492667501175993225 : Int) * (3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449 : Int) = (2050953881126587810345426540193821933816256107638547808769714291896493544239390822368929604207906728515625 : Int) * 618175042763146246099685966705662312883211791864281097962944156205873727711568991157552586714331041 * 4986293830725992003498889 := rfl
  have hBridge15 : (q11EdgeS004G010082P00LogP4 * (q11EdgeS004G010082P00LogY ^ 2)) = N3.frac (2050953881126587810345426540193821933816256107638547808769714291896493544239390822368929604207906728515625) (3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2050953881126587810345426540193821933816256107638547808769714291896493544239390822368929604207906728515625 : Int) * 3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449 = (2050953881126587810345426540193821933816256107638547808769714291896493544239390822368929604207906728515625 : Int) * 3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449 := rfl
  have hBridge19 : (q11EdgeS004G010082P00LogP4 * (q11EdgeS004G010082P00LogY ^ 2)) = q11EdgeS004G010082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 4 q11EdgeS004G010082P00LogP4 q11EdgeS004G010082P00LogP5 q11EdgeS004G010082P00LogP4_exact hBridge19
theorem q11EdgeS004G010082P00LogP6_exact : (q11EdgeS004G010082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P00LogP6 := by
  have hBridge1 : q11EdgeS004G010082P00LogP6 = N3.frac (2367811217143724174207667905445995257912541093351818501150275149036408245377919517901005969266938503260252651483853789306640625) (15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161) := rfl
  have hBridge2 : q11EdgeS004G010082P00LogP5 = N3.frac (2050953881126587810345426540193821933816256107638547808769714291896493544239390822368929604207906728515625) (3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449) := rfl
  have hBridge3 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hInt4 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge8 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge10 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge9.trans hBridge8
  have hInt11 : (3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2050953881126587810345426540193821933816256107638547808769714291896493544239390822368929604207906728515625 : Int) * (1154492667501175993225 : Int) * (15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161 : Int) = (2367811217143724174207667905445995257912541093351818501150275149036408245377919517901005969266938503260252651483853789306640625 : Int) * 3082402402038652416123153627418934637003149794571625835619015200820440758669978875320019737341666675751945663693991021713449 * 4986293830725992003498889 := rfl
  have hBridge15 : (q11EdgeS004G010082P00LogP5 * (q11EdgeS004G010082P00LogY ^ 2)) = N3.frac (2367811217143724174207667905445995257912541093351818501150275149036408245377919517901005969266938503260252651483853789306640625) (15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2367811217143724174207667905445995257912541093351818501150275149036408245377919517901005969266938503260252651483853789306640625 : Int) * 15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161 = (2367811217143724174207667905445995257912541093351818501150275149036408245377919517901005969266938503260252651483853789306640625 : Int) * 15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161 := rfl
  have hBridge19 : (q11EdgeS004G010082P00LogP5 * (q11EdgeS004G010082P00LogY ^ 2)) = q11EdgeS004G010082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00LogY ^ 2) 5 q11EdgeS004G010082P00LogP5 q11EdgeS004G010082P00LogP6 q11EdgeS004G010082P00LogP5_exact hBridge19
def q11EdgeS004G010082P00LogPositive : QI := ⟨((24339221321 : Rat) / 17179869184), ((778855082273 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082P00LogPositive_exact : logPos q11EdgeS004G010082P00LogArgument q11EdgeS004G010082P00LogK = q11EdgeS004G010082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P00LogArgument q11EdgeS004G010082P00LogK q11EdgeS004G010082P00LogDown q11EdgeS004G010082P00LogUp q11EdgeS004G010082P00LogY q11EdgeS004G010082P00LogH0 q11EdgeS004G010082P00LogP6 q11EdgeS004G010082P00LogPositive
    q11EdgeS004G010082P00LogDown_exact q11EdgeS004G010082P00LogUp_exact q11EdgeS004G010082P00LogY_exact q11EdgeS004G010082P00LogH0_exact q11EdgeS004G010082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P00LogDown = N3.frac (1133489453891) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P00LogUp = N3.frac (283372363473) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G010082P00LogY = N3.frac (33977826115) (2233001081667) := rfl
  have hBridge7 : q11EdgeS004G010082P00LogH0 = N3.frac (26373700583516997030571803020332327681191416525967895939015784337330129432956582019519102084327990050967482614484045702393372) (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397) := rfl
  have hBridge8 : q11EdgeS004G010082P00LogP6 = N3.frac (2367811217143724174207667905445995257912541093351818501150275149036408245377919517901005969266938503260252651483853789306640625) (15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1133489453891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133489453890 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233001081667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233001081666 rfl
  have hInt15 : (0 : Int) * 2233001081667 ≤ (33977826115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33977826115 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G010082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33977826115 : Int) * (26373700583516997030571803020332327681191416525967895939015784337330129432956582019519102084327990050967482614484045702393372 : Int) * (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 : Int) = (896121012435814560251740062046883639464723106749874550288292964454143641223442294203955586542230512579223111794224485317635033144509780 : Int) * 2233001081667 * 26371664995219581782386981034584218561026948242446132149184907829241548713065374822182391086145370448099979567159700963548397 := rfl
  have hBridge21 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0) = N3.frac (896121012435814560251740062046883639464723106749874550288292964454143641223442294203955586542230512579223111794224485317635033144509780) (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (896121012435814560251740062046883639464723106749874550288292964454143641223442294203955586542230512579223111794224485317635033144509780 : Int) * (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 : Int) = (1792242024871629120503480124093767278929446213499749100576585928908287282446884588407911173084461025158446223588448970635270066289019560 : Int) * 1 * 58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) = N3.frac (1792242024871629120503480124093767278929446213499749100576585928908287282446884588407911173084461025158446223588448970635270066289019560) (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34320699818063599800538946265989968233675822611422357163417665103577925541726665215224053061627728559944270040781887724700872776258340464131819469856572893434387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33977826115 : Int) * (2367811217143724174207667905445995257912541093351818501150275149036408245377919517901005969266938503260252651483853789306640625 : Int) * (34320699818063599800538946265989968233675822611422357163417665103577925541726665215224053061627728559944270040781887724700872776258340464131819469856572893434387 : Int) = (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875 : Int) * 2233001081667 * 15369764081100311459475302655493851667535947578511664916005647291758816124873848576490320141098348633460277085402755749376744117852064818379947858161 := rfl
  have hBridge31 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) = N3.frac (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875) (34320699818063599800538946265989968233675822611422357163417665103577925541726665215224053061627728559944270040781887724700872776258340464131819469856572893434387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233001081667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (33977826115 : Int) * (33977826115 : Int) * (4986293830725992003498889 : Int) = (1154492667501175993225 : Int) * 2233001081667 * 2233001081667 := rfl
  have hBridge36 : (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) = N3.frac (1154492667501175993225) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G010082P00LogY ^ 2) = (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogY) := pow_two q11EdgeS004G010082P00LogY
  have hBridge38 : (q11EdgeS004G010082P00LogY ^ 2) = N3.frac (1154492667501175993225) (4986293830725992003498889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4986293830725992003498889 - (1154492667501175993225 : Int) * 1) * (4986293830725992003498889 : Int) = (4985139338058490827505664 : Int) * 1 * 4986293830725992003498889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2)) = N3.frac (4985139338058490827505664) (4986293830725992003498889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34320699818063599800538946265989968233675822611422357163417665103577925541726665215224053061627728559944270040781887724700872776258340464131819469856572893434387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4986293830725992003498889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34312753435915138573368883805949671906424468748654570510264034986545760884584042611990288221578101154908835098871515992177340679691009848889184035908827282931712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4985139338058490827505664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875 : Int) * 4986293830725992003498889 * (34312753435915138573368883805949671906424468748654570510264034986545760884584042611990288221578101154908835098871515992177340679691009848889184035908827282931712 : Int) = (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875 : Int) * 34320699818063599800538946265989968233675822611422357163417665103577925541726665215224053061627728559944270040781887724700872776258340464131819469856572893434387 * (4985139338058490827505664 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))) = N3.frac (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875) (34312753435915138573368883805949671906424468748654570510264034986545760884584042611990288221578101154908835098871515992177340679691009848889184035908827282931712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34312753435915138573368883805949671906424468748654570510264034986545760884584042611990288221578101154908835098871515992177340679691009848889184035908827282931712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875 : Int) * (17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856 : Int) = (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875 : Int) * 1 * 34312753435915138573368883805949671906424468748654570510264034986545760884584042611990288221578101154908835098871515992177340679691009848889184035908827282931712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2)))) = N3.frac (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875) (17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G010082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G010082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G010082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((283372363473 : Int) * 1099511627776 - (1133489453891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G010082P00LogUp - q11EdgeS004G010082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133489453891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1133489453891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1133489453891 : Int) = (1 : Int) * 1099511627776 * (1133489453891 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G010082P00LogUp - q11EdgeS004G010082P00LogDown) / q11EdgeS004G010082P00LogDown) = N3.frac (1) (1133489453891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1792242024871629120503480124093767278929446213499749100576585928908287282446884588407911173084461025158446223588448970635270066289019560 : Int) * 17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856 - (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875 : Int) * 58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799) * (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) = (40205592996791231015514148132473995217101892858531488177213421237284166737736083659858816114256475630821910676308825862863546243511301307061291104594990621560905 : Int) * 58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 * 17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) = N3.frac (40205592996791231015514148132473995217101892858531488177213421237284166737736083659858816114256475630821910676308825862863546243511301307061291104594990621560905) (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G010082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((40205592996791231015514148132473995217101892858531488177213421237284166737736083659858816114256475630821910676308825862863546243511301307061291104594990621560905 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912) * (629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 : Int) = (892428060627452906044642506439582274304563976378761278261646401935153061842756829692665373479583103902110976974401639483329330206729931283140182377198530564678559140135099249629 : Int) * 1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) + ((q11EdgeS004G010082P00LogK : Rat) * L2.lo)) = N3.frac (892428060627452906044642506439582274304563976378761278261646401935153061842756829692665373479583103902110976974401639483329330206729931283140182377198530564678559140135099249629) (629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1792242024871629120503480124093767278929446213499749100576585928908287282446884588407911173084461025158446223588448970635270066289019560 : Int) * 17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856 + (80453077809255966954750107990910288396466899147700071551123976498364789165603201839705010607329070482175225183086080783144881571044921875 : Int) * 58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799) * (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) = (40205592996791231015526537906456620636012924375162088361626477139752912548754956752239564291787978523905225247942354539717801228189496563501895416356931539529655 : Int) * 58887956459685086504249496459405174782381113675718237651110322595088075208493253793218067080923031188211670858428210722535832639503937799 * 17156376717957569286684441902974835953212234374327285255132017493272880442292021305995144110789050577454417549435757996088670339845504924444592017954413641465856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) = N3.frac (40205592996791231015526537906456620636012924375162088361626477139752912548754956752239564291787978523905225247942354539717801228189496563501895416356931539529655) (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133489453891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((40205592996791231015526537906456620636012924375162088361626477139752912548754956752239564291787978523905225247942354539717801228189496563501895416356931539529655 : Int) * 1133489453891 + (1 : Int) * 1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912) * (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) = (40205592997956694887067568050944117837092485158896573969156672913295554337020028470301952596840904425923830017232089873381641842156237751276968150866657744220087 : Int) * 1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 * 1133489453891 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) + ((q11EdgeS004G010082P00LogUp - q11EdgeS004G010082P00LogDown) / q11EdgeS004G010082P00LogDown)) = N3.frac (40205592997956694887067568050944117837092485158896573969156672913295554337020028470301952596840904425923830017232089873381641842156237751276968150866657744220087) (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G010082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((40205592997956694887067568050944117837092485158896573969156672913295554337020028470301952596840904425923830017232089873381641842156237751276968150866657744220087 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912) * (629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 : Int) = (892428060628008642526402293967160431867840265533492652300694566192993118037336085514087549874378235621807580527212679312319349004250589383083978667886031938457688726719657593891 : Int) * 1321041007282732835074702026529062368397342046823200964645165346982011794056485640561626096530756894463990151306553365698827616168103879182233585382489850392870912 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) + ((q11EdgeS004G010082P00LogUp - q11EdgeS004G010082P00LogDown) / q11EdgeS004G010082P00LogDown)) + ((q11EdgeS004G010082P00LogK : Rat) * L2.hi)) = N3.frac (892428060628008642526402293967160431867840265533492652300694566192993118037336085514087549874378235621807580527212679312319349004250589383083978667886031938457688726719657593891) (629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557710164544 : Int) * 629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 ≤ (892428060627452906044642506439582274304563976378761278261646401935153061842756829692665373479583103902110976974401639483329330206729931283140182377198530564678559140135099249629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90431774493726867750462836979361449375166985765998805543529092451052739282299102381498244880094580328945305240834116556287328828101475920463189092776887112225868510897954095104 rfl
  have hInt114 : (892428060627452906044642506439582274304563976378761278261646401935153061842756829692665373479583103902110976974401639483329330206729931283140182377198530564678559140135099249629 : Int) * 1099511627776 < ((1557710164544 : Int)+1) * 629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539489665288765214404145902172146103914886404175789374161692725987482852823797947599440712587345497673979686036170776603019968004986387611714538312051113143774131489102045904895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) + ((q11EdgeS004G010082P00LogK : Rat) * L2.lo))) = N3.frac (1557710164544) 1099511627776 := root129_rdn_cert (1557710164544 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557710164546 : Int)-1) * 629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 < (892428060628008642526402293967160431867840265533492652300694566192993118037336085514087549874378235621807580527212679312319349004250589383083978667886031938457688726719657593891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71549058385446103063216611288772304228661797515165494640650430369666902830823191546357778576597235535831496879813465515756972450976366075050967310075863298255545876452963516415 rfl
  have hInt118 : (892428060628008642526402293967160431867840265533492652300694566192993118037336085514087549874378235621807580527212679312319349004250589383083978667886031938457688726719657593891 : Int) * 1099511627776 ≤ (1557710164546 : Int) * 629921439782492082154608739151507553290053389941788179705221818438535592106097049980938957467440078002924991277004893159307296833087863532177727404828000256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558372381397045979091392127862735249061391592426622685064571388068868689275273858434581178890842842467093494397191427643550324382111497457126760094752136957744454123547036483584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) + ((q11EdgeS004G010082P00LogUp - q11EdgeS004G010082P00LogDown) / q11EdgeS004G010082P00LogDown)) + ((q11EdgeS004G010082P00LogK : Rat) * L2.hi))) = N3.frac (1557710164546) 1099511627776 := root129_rup_cert (1557710164546 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G010082P00LogPositive.lo = N3.frac (24339221321) (17179869184) := rfl
  have hBridge121 : q11EdgeS004G010082P00LogPositive.hi = N3.frac (778855082273) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557710164544 : Int) * 17179869184 = (24339221321 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) + ((q11EdgeS004G010082P00LogK : Rat) * L2.lo))) = q11EdgeS004G010082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557710164546 : Int) * 549755813888 = (778855082273 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P00LogY * q11EdgeS004G010082P00LogP6) / ((1 : Rat) - (q11EdgeS004G010082P00LogY ^ 2))))) + ((q11EdgeS004G010082P00LogUp - q11EdgeS004G010082P00LogDown) / q11EdgeS004G010082P00LogDown)) + ((q11EdgeS004G010082P00LogK : Rat) * L2.hi))) = q11EdgeS004G010082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G010082P00LogValue : QI := ⟨((24339221321 : Rat) / 17179869184), ((778855082273 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082P00LogValue_exact : logI q11EdgeS004G010082P00LogArgument = q11EdgeS004G010082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P00LogArgument q11EdgeS004G010082P00LogK q11EdgeS004G010082P00LogPositive q11EdgeS004G010082P00LogValue q11EdgeS004G010082P00LogK_exact q11EdgeS004G010082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P00LogArgument = N3.frac (30593258736196839360992666780376545811441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (30593258736196839360992666780376545811441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30593258736196839360992666780376545811440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P00LogPositive.lo = N3.frac (24339221321) (17179869184) := rfl
  have hBridge10 : q11EdgeS004G010082P00LogPositive.hi = N3.frac (778855082273) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G010082P00LogValue.lo = N3.frac (24339221321) (17179869184) := rfl
  have hBridge12 : q11EdgeS004G010082P00LogValue.hi = N3.frac (778855082273) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24339221321 : Int) * 17179869184 = (24339221321 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS004G010082P00LogPositive.lo = q11EdgeS004G010082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778855082273 : Int) * 549755813888 = (778855082273 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G010082P00LogPositive.hi = q11EdgeS004G010082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P00AtanMagnitude : Rat := ((55087864491989876493 : Rat) / 19093929831250000000)
def q11EdgeS004G010082P00AtanReduced : Rat := ((19093929831250000000 : Rat) / 55087864491989876493)
def q11EdgeS004G010082P00AtanRatio : Rat := ((21287854833010123507 : Rat) / 239445387799209505972)
def q11EdgeS004G010082P00AtanDown : Rat := ((97751909671 : Rat) / 1099511627776)
def q11EdgeS004G010082P00AtanUp : Rat := ((12218988709 : Rat) / 137438953472)
def q11EdgeS004G010082P00AtanIndex : Nat := 1
theorem q11EdgeS004G010082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P00AtanArgument = q11EdgeS004G010082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P00AtanArgument = N3.frac (55087864491989876493) (19093929831250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt5 : (0 : Int) * 19093929831250000000 ≤ (55087864491989876493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55087864491989876493 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P00AtanMagnitude = N3.frac (55087864491989876493) (19093929831250000000) := rfl
  have hInt8 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55087864491989876493 : Int) * 19093929831250000000 = (55087864491989876493 : Int) * 19093929831250000000 := rfl
  have hBridge11 : q11EdgeS004G010082P00AtanArgument = q11EdgeS004G010082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P00AtanMagnitude = q11EdgeS004G010082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P00AtanMagnitude = N3.frac (55087864491989876493) (19093929831250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt5 : (1 : Int) * 19093929831250000000 < (55087864491989876493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35993934660739876492 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 19093929831250000000 * (55087864491989876493 : Int) = (19093929831250000000 : Int) * 1 * (55087864491989876493 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P00AtanMagnitude) = N3.frac (19093929831250000000) (55087864491989876493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P00AtanReduced = N3.frac (19093929831250000000) (55087864491989876493) := rfl
  have hInt14 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (19093929831250000000 : Int) * 55087864491989876493 = (19093929831250000000 : Int) * 55087864491989876493 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P00AtanMagnitude) = q11EdgeS004G010082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P00AtanIndex_exact : atIdx q11EdgeS004G010082P00AtanReduced = q11EdgeS004G010082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P00AtanReduced = N3.frac (19093929831250000000) (55087864491989876493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (55087864491989876493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55087864491989876492 rfl
  have hInt12 : (1 : Int) * 55087864491989876493 ≤ (19093929831250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97663574158010123507 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (55087864491989876493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55087864491989876492 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (19093929831250000000 : Int) * 8 < (3 : Int) * 55087864491989876493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12512154825969629478 rfl
  have hBridge25 : q11EdgeS004G010082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G010082P00AtanIndex]
theorem q11EdgeS004G010082P00AtanRatio_exact : (q11EdgeS004G010082P00AtanReduced - (q11EdgeS004G010082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P00AtanReduced * ((q11EdgeS004G010082P00AtanIndex : Rat) / 4)) = q11EdgeS004G010082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P00AtanReduced = N3.frac (19093929831250000000) (55087864491989876493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G010082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G010082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220351457967959505972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((19093929831250000000 : Int) * 4 - (1 : Int) * 55087864491989876493) * (220351457967959505972 : Int) = (21287854833010123507 : Int) * 55087864491989876493 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082P00AtanReduced - ((q11EdgeS004G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21287854833010123507) (220351457967959505972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19093929831250000000 : Int) * (1 : Int) * (55087864491989876493 : Int) = (4773482457812500000 : Int) * 55087864491989876493 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082P00AtanReduced * ((q11EdgeS004G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4773482457812500000) (55087864491989876493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 55087864491989876493 + (4773482457812500000 : Int) * 1) * (55087864491989876493 : Int) = (59861346949802376493 : Int) * 1 * 55087864491989876493 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P00AtanReduced * ((q11EdgeS004G010082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (59861346949802376493) (55087864491989876493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (220351457967959505972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (55087864491989876493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239445387799209505972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59861346949802376493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21287854833010123507 : Int) * 55087864491989876493 * (239445387799209505972 : Int) = (21287854833010123507 : Int) * 220351457967959505972 * (59861346949802376493 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P00AtanReduced - ((q11EdgeS004G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P00AtanReduced * ((q11EdgeS004G010082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21287854833010123507) (239445387799209505972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P00AtanRatio = N3.frac (21287854833010123507) (239445387799209505972) := rfl
  have hInt35 : (239445387799209505972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (239445387799209505972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21287854833010123507 : Int) * 239445387799209505972 = (21287854833010123507 : Int) * 239445387799209505972 := rfl
  have hBridge38 : ((q11EdgeS004G010082P00AtanReduced - ((q11EdgeS004G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P00AtanReduced * ((q11EdgeS004G010082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P00AtanDown_exact : rdn q11EdgeS004G010082P00AtanRatio = q11EdgeS004G010082P00AtanDown := by
  have hBridge1 : q11EdgeS004G010082P00AtanRatio = N3.frac (21287854833010123507) (239445387799209505972) := rfl
  have hInt2 : 0 < (239445387799209505972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97751909671 : Int) * 239445387799209505972 ≤ (21287854833010123507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16256442088892675220 rfl
  have hInt4 : (21287854833010123507 : Int) * 1099511627776 < ((97751909671 : Int)+1) * 239445387799209505972 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223188945710316830751 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P00AtanRatio) = N3.frac (97751909671) 1099511627776 := root129_rdn_cert (97751909671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97751909671 : Int) * 1099511627776 = (97751909671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P00AtanRatio) = q11EdgeS004G010082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P00AtanUp_exact : rup q11EdgeS004G010082P00AtanRatio = q11EdgeS004G010082P00AtanUp := by
  have hBridge1 : q11EdgeS004G010082P00AtanRatio = N3.frac (21287854833010123507) (239445387799209505972) := rfl
  have hInt2 : 0 < (239445387799209505972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97751909672 : Int)-1) * 239445387799209505972 < (21287854833010123507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16256442088892675219 rfl
  have hInt4 : (21287854833010123507 : Int) * 1099511627776 ≤ (97751909672 : Int) * 239445387799209505972 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223188945710316830752 rfl
  have hBridge5 : (rup q11EdgeS004G010082P00AtanRatio) = N3.frac (97751909672) 1099511627776 := root129_rup_cert (97751909672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P00AtanUp = N3.frac (12218988709) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97751909672 : Int) * 137438953472 = (12218988709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P00AtanRatio) = q11EdgeS004G010082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P00AtanH0 : Rat := ((8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G010082P00AtanH1 : Rat := ((2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G010082P00AtanH2 : Rat := ((1217554422226936401334576574743822319267524969938102018053544241090183982293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G010082P00AtanH3 : Rat := ((143804924786611777562432502081397117147034075897695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G010082P00AtanH4 : Rat := ((13212185093161974831813767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P00AtanP1 : Rat := ((9555435844327343328241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082P00AtanP2 : Rat := ((91306354175055808680043771395351895068154081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082P00AtanP3 : Rat := ((872472009499175850826910875035332658333682570471275514402746701521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082P00AtanP4 : Rat := ((8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082P00AtanP5 : Rat := ((79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082P00AtanP6 : Rat := ((761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082P00AtanH6_exact : hsum (-q11EdgeS004G010082P00AtanDown ^ 2) 6 0 = q11EdgeS004G010082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge8 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (-9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P00AtanH5_exact : hsum (-q11EdgeS004G010082P00AtanDown ^ 2) 5 1 = q11EdgeS004G010082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge8 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (-9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9555435844327343328241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH6)) = q11EdgeS004G010082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P00AtanDown ^ 2) 5 0 q11EdgeS004G010082P00AtanH6 q11EdgeS004G010082P00AtanH5 q11EdgeS004G010082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1abfcc74575f1905 : q11EdgeS004G010082P00AtanH4 = N3.frac (13212185093161974831813767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanH4_exact : hsum (-q11EdgeS004G010082P00AtanDown ^ 2) 4 2 = q11EdgeS004G010082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge8 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (-9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P00AtanH4 = N3.frac (13212185093161974831813767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1abfcc74575f1905
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9555435844327343328241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9555435844327343328241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH5) = N3.frac (-9555435844327343328241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9555435844327343328241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212185093161974831813767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH5)) = N3.frac (13212185093161974831813767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13212185093161974831813767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212185093161974831813767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH5)) = q11EdgeS004G010082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P00AtanDown ^ 2) 4 1 q11EdgeS004G010082P00AtanH5 q11EdgeS004G010082P00AtanH4 q11EdgeS004G010082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c00017a50ab5ba4c : q11EdgeS004G010082P00AtanH3 = N3.frac (143804924786611777562432502081397117147034075897695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanH3_exact : hsum (-q11EdgeS004G010082P00AtanDown ^ 2) 3 3 = q11EdgeS004G010082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge8 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (-9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P00AtanH3 = N3.frac (143804924786611777562432502081397117147034075897695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c00017a50ab5ba4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P00AtanH4 = N3.frac (13212185093161974831813767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1abfcc74575f1905
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9555435844327343328241 : Int) * (13212185093161974831813767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-126248187021087334247470908216414542700463693847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH4) = N3.frac (-126248187021087334247470908216414542700463693847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-126248187021087334247470908216414542700463693847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143804924786611777562432502081397117147034075897695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH4)) = N3.frac (143804924786611777562432502081397117147034075897695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143804924786611777562432502081397117147034075897695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143804924786611777562432502081397117147034075897695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH4)) = q11EdgeS004G010082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P00AtanDown ^ 2) 3 2 q11EdgeS004G010082P00AtanH4 q11EdgeS004G010082P00AtanH3 q11EdgeS004G010082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e3b7a0c21da5d888 : q11EdgeS004G010082P00AtanH2 = N3.frac (1217554422226936401334576574743822319267524969938102018053544241090183982293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanH2_exact : hsum (-q11EdgeS004G010082P00AtanDown ^ 2) 2 4 = q11EdgeS004G010082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge8 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (-9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P00AtanH2 = N3.frac (1217554422226936401334576574743822319267524969938102018053544241090183982293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3b7a0c21da5d888
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P00AtanH3 = N3.frac (143804924786611777562432502081397117147034075897695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c00017a50ab5ba4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9555435844327343328241 : Int) * (143804924786611777562432502081397117147034075897695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1374118732896787813329718654204042440184274119340383984945771281120304495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH3) = N3.frac (-1374118732896787813329718654204042440184274119340383984945771281120304495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1374118732896787813329718654204042440184274119340383984945771281120304495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217554422226936401334576574743822319267524969938102018053544241090183982293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH3)) = N3.frac (1217554422226936401334576574743822319267524969938102018053544241090183982293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217554422226936401334576574743822319267524969938102018053544241090183982293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217554422226936401334576574743822319267524969938102018053544241090183982293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH3)) = q11EdgeS004G010082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P00AtanDown ^ 2) 2 3 q11EdgeS004G010082P00AtanH3 q11EdgeS004G010082P00AtanH2 q11EdgeS004G010082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28e531d6938c1673 : q11EdgeS004G010082P00AtanH1 = N3.frac (2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanH1_exact : hsum (-q11EdgeS004G010082P00AtanDown ^ 2) 1 5 = q11EdgeS004G010082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge8 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (-9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P00AtanH1 = N3.frac (2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28e531d6938c1673
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P00AtanH2 = N3.frac (1217554422226936401334576574743822319267524969938102018053544241090183982293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3b7a0c21da5d888
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9555435844327343328241 : Int) * (1217554422226936401334576574743822319267524969938102018053544241090183982293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11634263168566536708507095587483760517265236422854533809563683538901167501381792845290818030836613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH2) = N3.frac (-11634263168566536708507095587483760517265236422854533809563683538901167501381792845290818030836613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11634263168566536708507095587483760517265236422854533809563683538901167501381792845290818030836613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH2)) = N3.frac (2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH2)) = q11EdgeS004G010082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P00AtanDown ^ 2) 1 4 q11EdgeS004G010082P00AtanH2 q11EdgeS004G010082P00AtanH1 q11EdgeS004G010082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7300d58a375f7feb : q11EdgeS004G010082P00AtanH0 = N3.frac (8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanH0_exact : hsum (-q11EdgeS004G010082P00AtanDown ^ 2) 0 6 = q11EdgeS004G010082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge8 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (-9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P00AtanH0 = N3.frac (8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7300d58a375f7feb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P00AtanH1 = N3.frac (2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_28e531d6938c1673
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9555435844327343328241 : Int) * (2455430763320084608457742975038348931848858486899079415479269373495762615775258042431230392380908667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23462711129092785791100358421954911581423685700159960479951342961774790571753182394554988854448760533944698959283622764747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH1) = N3.frac (-23462711129092785791100358421954911581423685700159960479951342961774790571753182394554988854448760533944698959283622764747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23462711129092785791100358421954911581423685700159960479951342961774790571753182394554988854448760533944698959283622764747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH1)) = N3.frac (8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P00AtanDown ^ 2)) * q11EdgeS004G010082P00AtanH1)) = q11EdgeS004G010082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P00AtanDown ^ 2) 0 5 q11EdgeS004G010082P00AtanH1 q11EdgeS004G010082P00AtanH0 q11EdgeS004G010082P00AtanH1_exact hBridge33
theorem q11EdgeS004G010082P00AtanP0_exact : (q11EdgeS004G010082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a890fa47fbbf2bc7 : q11EdgeS004G010082P00AtanP1 = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanP1_exact : (q11EdgeS004G010082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P00AtanP1 = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a890fa47fbbf2bc7
  have hBridge2 : q11EdgeS004G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge10 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9555435844327343328241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P00AtanP0 * (q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9555435844327343328241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9555435844327343328241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P00AtanP0 * (q11EdgeS004G010082P00AtanDown ^ 2)) = q11EdgeS004G010082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00AtanDown ^ 2) 0 q11EdgeS004G010082P00AtanP0 q11EdgeS004G010082P00AtanP1 q11EdgeS004G010082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9012b0846120a6bd : q11EdgeS004G010082P00AtanP2 = N3.frac (91306354175055808680043771395351895068154081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanP2_exact : (q11EdgeS004G010082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P00AtanP2 = N3.frac (91306354175055808680043771395351895068154081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9012b0846120a6bd
  have hBridge2 : q11EdgeS004G010082P00AtanP1 = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a890fa47fbbf2bc7
  have hBridge3 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge10 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9555435844327343328241 : Int) * (9555435844327343328241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (91306354175055808680043771395351895068154081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P00AtanP1 * (q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (91306354175055808680043771395351895068154081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91306354175055808680043771395351895068154081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (91306354175055808680043771395351895068154081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P00AtanP1 * (q11EdgeS004G010082P00AtanDown ^ 2)) = q11EdgeS004G010082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00AtanDown ^ 2) 1 q11EdgeS004G010082P00AtanP1 q11EdgeS004G010082P00AtanP2 q11EdgeS004G010082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf19e895cf5c3382 : q11EdgeS004G010082P00AtanP3 = N3.frac (872472009499175850826910875035332658333682570471275514402746701521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanP3_exact : (q11EdgeS004G010082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P00AtanP3 = N3.frac (872472009499175850826910875035332658333682570471275514402746701521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf19e895cf5c3382
  have hBridge2 : q11EdgeS004G010082P00AtanP2 = N3.frac (91306354175055808680043771395351895068154081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9012b0846120a6bd
  have hBridge3 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge10 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91306354175055808680043771395351895068154081 : Int) * (9555435844327343328241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (872472009499175850826910875035332658333682570471275514402746701521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P00AtanP2 * (q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (872472009499175850826910875035332658333682570471275514402746701521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (872472009499175850826910875035332658333682570471275514402746701521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (872472009499175850826910875035332658333682570471275514402746701521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P00AtanP2 * (q11EdgeS004G010082P00AtanDown ^ 2)) = q11EdgeS004G010082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00AtanDown ^ 2) 2 q11EdgeS004G010082P00AtanP2 q11EdgeS004G010082P00AtanP3 q11EdgeS004G010082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1329eb8c3d6a9b7c : q11EdgeS004G010082P00AtanP4 = N3.frac (8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanP4_exact : (q11EdgeS004G010082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P00AtanP4 = N3.frac (8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1329eb8c3d6a9b7c
  have hBridge2 : q11EdgeS004G010082P00AtanP3 = N3.frac (872472009499175850826910875035332658333682570471275514402746701521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf19e895cf5c3382
  have hBridge3 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge10 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (872472009499175850826910875035332658333682570471275514402746701521 : Int) * (9555435844327343328241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P00AtanP3 * (q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P00AtanP3 * (q11EdgeS004G010082P00AtanDown ^ 2)) = q11EdgeS004G010082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00AtanDown ^ 2) 3 q11EdgeS004G010082P00AtanP3 q11EdgeS004G010082P00AtanP4 q11EdgeS004G010082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8349a31ce4c3b8b4 : q11EdgeS004G010082P00AtanP5 = N3.frac (79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanP5_exact : (q11EdgeS004G010082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P00AtanP5 = N3.frac (79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8349a31ce4c3b8b4
  have hBridge2 : q11EdgeS004G010082P00AtanP4 = N3.frac (8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1329eb8c3d6a9b7c
  have hBridge3 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge10 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8336850312740731304837234805662236387748219177248831780495623438539617155311968756954561 : Int) * (9555435844327343328241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P00AtanP4 * (q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P00AtanP4 * (q11EdgeS004G010082P00AtanDown ^ 2)) = q11EdgeS004G010082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00AtanDown ^ 2) 4 q11EdgeS004G010082P00AtanP4 q11EdgeS004G010082P00AtanP5 q11EdgeS004G010082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44b311d7585c8418 : q11EdgeS004G010082P00AtanP6 = N3.frac (761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanP6_exact : (q11EdgeS004G010082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P00AtanP6 = N3.frac (761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44b311d7585c8418
  have hBridge2 : q11EdgeS004G010082P00AtanP5 = N3.frac (79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8349a31ce4c3b8b4
  have hBridge3 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97751909671 : Int) * (97751909671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9555435844327343328241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P00AtanDown ^ 2) = (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanDown) := pow_two q11EdgeS004G010082P00AtanDown
  have hBridge10 : (q11EdgeS004G010082P00AtanDown ^ 2) = N3.frac (9555435844327343328241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79662238307154406117434176759719026920759099264704475963475595590604560104811108250565496924248197612945057201 : Int) * (9555435844327343328241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P00AtanP5 * (q11EdgeS004G010082P00AtanDown ^ 2)) = N3.frac (761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P00AtanP5 * (q11EdgeS004G010082P00AtanDown ^ 2)) = q11EdgeS004G010082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P00AtanDown ^ 2) 5 q11EdgeS004G010082P00AtanP5 q11EdgeS004G010082P00AtanP6 q11EdgeS004G010082P00AtanP5_exact hBridge19
def q11EdgeS004G010082P00AtanSeries : QI := ⟨((1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573 : Rat) / (3465 * 2 ^ 520)), ((1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G010082P00AtanShifted : QI := ⟨((378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973 : Rat) / (330448150634765625 * 2 ^ 520)), ((378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G010082P00AtanPositive : QI := ⟨((1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029 : Rat) / (330448150634765625 * 2 ^ 520)), ((1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G010082P00AtanValue : QI := ⟨((680128179659 : Rat) / 549755813888), ((170032044915 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2ea63c0eae33880f : q11EdgeS004G010082P00AtanSeries.lo = N3.frac (1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14a4ca883f0fb16a : q11EdgeS004G010082P00AtanSeries.hi = N3.frac (1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanSeries_exact : atser q11EdgeS004G010082P00AtanRatio = q11EdgeS004G010082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P00AtanRatio q11EdgeS004G010082P00AtanDown q11EdgeS004G010082P00AtanUp q11EdgeS004G010082P00AtanH0 q11EdgeS004G010082P00AtanP6 q11EdgeS004G010082P00AtanSeries
    q11EdgeS004G010082P00AtanDown_exact q11EdgeS004G010082P00AtanUp_exact q11EdgeS004G010082P00AtanH0_exact q11EdgeS004G010082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P00AtanDown = N3.frac (97751909671) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P00AtanUp = N3.frac (12218988709) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G010082P00AtanH0 = N3.frac (8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7300d58a375f7feb
  have hBridge7 : q11EdgeS004G010082P00AtanP6 = N3.frac (761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44b311d7585c8418
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97751909671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97751909671 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G010082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (97751909671 : Int) * (8924033116442045477366659572568481232971006886453099511478283327451569219716601556997166160261228825391459791926286441783093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (872341279099455454410019781484721646947040572126482337023999379503191108992941187618684944500833549903127408795206807347652907110992403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanH0) = N3.frac (872341279099455454410019781484721646947040572126482337023999379503191108992941187618684944500833549903127408795206807347652907110992403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97751909671 : Int) * (761207407359529996079655014860819639323190764019366355016124799946885049869972701400838278551000824956673891644432619174045463713441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (74409477725104876797793421133517004020143343139922576830192749192870852992709901802570598568596569407811268744630619039547234796563592860587911 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanP6) = N3.frac (74409477725104876797793421133517004020143343139922576830192749192870852992709901802570598568596569407811268744630619039547234796563592860587911) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (74409477725104876797793421133517004020143343139922576830192749192870852992709901802570598568596569407811268744630619039547234796563592860587911 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5723805978854221292137955471809000309241795626147890525399442245605450230208453984813122966815120723677789903433124541503633445889507143122147 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanP6) / (13 : Rat)) = N3.frac (5723805978854221292137955471809000309241795626147890525399442245605450230208453984813122966815120723677789903433124541503633445889507143122147) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((872341279099455454410019781484721646947040572126482337023999379503191108992941187618684944500833549903127408795206807347652907110992403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (5723805978854221292137955471809000309241795626147890525399442245605450230208453984813122966815120723677789903433124541503633445889507143122147 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanH0) - ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanP6) / (13 : Rat))) = N3.frac (1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((872341279099455454410019781484721646947040572126482337023999379503191108992941187618684944500833549903127408795206807347652907110992403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (5723805978854221292137955471809000309241795626147890525399442245605450230208453984813122966815120723677789903433124541503633445889507143122147 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1054595895819003001099395300917557581629254780163041716042677660354698781251009380850319927087547713482991314188668348610101100426052724311307190450428211420283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanH0) + ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanP6) / (13 : Rat))) = N3.frac (1054595895819003001099395300917557581629254780163041716042677660354698781251009380850319927087547713482991314188668348610101100426052724311307190450428211420283) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12218988709 : Int) * 1099511627776 - (97751909671 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G010082P00AtanUp - q11EdgeS004G010082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1054595895819003001099395300917557581629254780163041716042677660354698781251009380850319927087547713482991314188668348610101100426052724311307190450428211420283 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanH0) + ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P00AtanUp - q11EdgeS004G010082P00AtanDown)) = N3.frac (1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G010082P00AtanSeries.lo = N3.frac (1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ea63c0eae33880f
  have hBridge52 : q11EdgeS004G010082P00AtanSeries.hi = N3.frac (1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14a4ca883f0fb16a
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanH0) - ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanP6) / (13 : Rat))) = q11EdgeS004G010082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanH0) + ((q11EdgeS004G010082P00AtanDown * q11EdgeS004G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P00AtanUp - q11EdgeS004G010082P00AtanDown)) = q11EdgeS004G010082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6aa87e59f46ffcec : q11EdgeS004G010082P00AtanShifted.lo = N3.frac (378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c157a5aef665cd4 : q11EdgeS004G010082P00AtanShifted.hi = N3.frac (378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanShifted_exact : atanS q11EdgeS004G010082P00AtanReduced = q11EdgeS004G010082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P00AtanReduced q11EdgeS004G010082P00AtanRatio q11EdgeS004G010082P00AtanIndex q11EdgeS004G010082P00AtanSeries q11EdgeS004G010082P00AtanShifted
    q11EdgeS004G010082P00AtanIndex_exact q11EdgeS004G010082P00AtanRatio_exact q11EdgeS004G010082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P00AtanSeries.lo = N3.frac (1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ea63c0eae33880f
  have hBridge9 : q11EdgeS004G010082P00AtanSeries.hi = N3.frac (1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14a4ca883f0fb16a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1054595895818963335123961841164003065597835143790898670398988455473357763116247335080224582501432958540831285402053261526070308872980104131527176165926374941573 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G010082P00AtanSeries.lo) = N3.frac (378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1054595895829819859826240213999294816030488101412460608607011785392425760116111293925330414961264574130106313868737148926436774374385451547035924359014506880123 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G010082P00AtanSeries.hi) = N3.frac (378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P00AtanShifted.lo = N3.frac (378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aa87e59f46ffcec
  have hBridge21 : q11EdgeS004G010082P00AtanShifted.hi = N3.frac (378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c157a5aef665cd4
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G010082P00AtanSeries.lo) = q11EdgeS004G010082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G010082P00AtanSeries.hi) = q11EdgeS004G010082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1d619433a4d1a9d5 : q11EdgeS004G010082P00AtanPositive.lo = N3.frac (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de41b1b28a8425c6 : q11EdgeS004G010082P00AtanPositive.hi = N3.frac (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P00AtanPositive_exact : atanP q11EdgeS004G010082P00AtanMagnitude = q11EdgeS004G010082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P00AtanMagnitude q11EdgeS004G010082P00AtanReduced q11EdgeS004G010082P00AtanShifted q11EdgeS004G010082P00AtanPositive
    q11EdgeS004G010082P00AtanReduced_exact q11EdgeS004G010082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P00AtanMagnitude = N3.frac (55087864491989876493) (19093929831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt7 : (1 : Int) * 19093929831250000000 < (55087864491989876493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35993934660739876492 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P00AtanShifted.lo = N3.frac (378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aa87e59f46ffcec
  have hBridge24 : q11EdgeS004G010082P00AtanShifted.hi = N3.frac (378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c157a5aef665cd4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (378436213266534027083249700645204154018151129151139613843377555596682303658613437770451397283058836850657616749363363511099403154638540397804557137945129784230570711051601291 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P00AtanShifted.hi) = N3.frac (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (378436213265498668203581951552373084730367959987399554400298377431812561241905848169775457762193921593215171221182685388258255043259219434077810017897832296078966153248569973 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P00AtanShifted.lo) = N3.frac (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P00AtanPositive.lo = N3.frac (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d619433a4d1a9d5
  have hBridge46 : q11EdgeS004G010082P00AtanPositive.hi = N3.frac (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de41b1b28a8425c6
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P00AtanShifted.hi) = q11EdgeS004G010082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P00AtanShifted.lo) = q11EdgeS004G010082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P00AtanValue_exact : atanI q11EdgeS004G010082P00AtanArgument = q11EdgeS004G010082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P00AtanArgument q11EdgeS004G010082P00AtanMagnitude q11EdgeS004G010082P00AtanPositive q11EdgeS004G010082P00AtanValue
    q11EdgeS004G010082P00AtanMagnitude_exact q11EdgeS004G010082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P00AtanArgument = N3.frac (55087864491989876493) (19093929831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt7 : (0 : Int) * 19093929831250000000 ≤ (55087864491989876493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55087864491989876493 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P00AtanPositive.lo = N3.frac (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d619433a4d1a9d5
  have hBridge10 : q11EdgeS004G010082P00AtanPositive.hi = N3.frac (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de41b1b28a8425c6
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1360256359318 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 664402377607630035832330920162232175262277250872277934454132218932133204752529850228009885796956316020556746630098797565087743712816866179505590786607168251765938243453845504 rfl
  have hInt13 : (1403207861999658044453132501498288034976420625766700890609528777224288246663286689353287521770778651725240600635086874520456690342263928479664963783486788996037500037575015029 : Int) * 1099511627776 < ((1360256359318 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 469827468028383122127239309788530930980789218081644015101828240113177155701689883039043201193969474432225489420100767039606035680332422513472744023111615748234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P00AtanPositive.lo) = N3.frac (1360256359318) 1099511627776 := root129_rdn_cert (1360256359318 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1360256359320 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 668561665322933912218267201583988758431783072710743392572875196968464008390889096235951477187062297831916721266272460913839266373191011472166498653140987108716702187957256191 rfl
  have hInt17 : (1403207862000693403338471399819299170054001646080194765583823287733927598827774081249190013093914665649018311598222181595561749633894247266415179800499832927653996269426640267 : Int) * 1099511627776 ≤ (1360256359320 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 465668180313079245741303028366774347811283396243178556983085262076846352063330637031101609803863492620865514783927103690854513019958277220811836156577796891283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS004G010082P00AtanPositive.hi) = N3.frac (1360256359320) 1099511627776 := root129_rup_cert (1360256359320 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P00AtanValue.lo = N3.frac (680128179659) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G010082P00AtanValue.hi = N3.frac (170032044915) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1360256359318 : Int) * 549755813888 = (680128179659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P00AtanPositive.lo) = q11EdgeS004G010082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1360256359320 : Int) * 137438953472 = (170032044915 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P00AtanPositive.hi) = q11EdgeS004G010082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P00 : EV := ⟨⟨((36171979399 : Rat) / 137438953472), ((72343958799 : Rat) / 274877906944)⟩, ⟨((24339221321 : Rat) / 34359738368), ((778855082273 : Rat) / 1099511627776)⟩, ⟨((680128179659 : Rat) / 549755813888), ((170032044915 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G010082P00AtU_exact : edge q11EdgeS004G010082P00U q11EdgeS004G010082Y = q11EdgeS004G010082P00 := by
  refine q11Edge082_exact q11EdgeS004G010082P00U q11EdgeS004G010082Y q11EdgeS004G010082P00LogArgument q11EdgeS004G010082P00AtanArgument q11EdgeS004G010082P00LogValue q11EdgeS004G010082P00AtanValue q11EdgeS004G010082P00
    q11EdgeS004G010082P00LogArgument_exact q11EdgeS004G010082P00AtanArgument_exact q11EdgeS004G010082P00LogValue_exact q11EdgeS004G010082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P00U = N3.frac (165263593475969629479) (86133886866642605000) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (86133886866642605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86133886866642604999 rfl
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (165263593475969629479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165263593475969629479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P00LogValue.lo = N3.frac (24339221321) (17179869184) := rfl
  have hBridge25 : q11EdgeS004G010082P00LogValue.hi = N3.frac (778855082273) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (24339221321 : Int) * (34359738368 : Int) = (24339221321 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.lo) = N3.frac (24339221321) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778855082273 : Int) * (1099511627776 : Int) = (778855082273 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.hi) = N3.frac (778855082273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P00AtanValue.lo = N3.frac (680128179659) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G010082P00AtanValue.hi = N3.frac (170032044915) (137438953472) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((24339221321 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10020517047 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.lo) - (1 : Rat)) = N3.frac (-10020517047) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2959537817356751214361968640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (165263593475969629479 : Int) * (-10020517047 : Int) * (2959537817356751214361968640000 : Int) = (-1656026655674431657048593228513 : Int) * 86133886866642605000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS004G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1656026655674431657048593228513) (2959537817356751214361968640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (680128179659 : Int) * (591907563471350242872393728 : Int) = (486986990199927733220390625 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P00AtanValue.lo) = N3.frac (486986990199927733220390625) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2959537817356751214361968640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2959537817356751214361968640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1656026655674431657048593228513 : Int) * 591907563471350242872393728 + (486986990199927733220390625 : Int) * 2959537817356751214361968640000) * (2959537817356751214361968640000 : Int) = (778908295325207009053359896487 : Int) * 2959537817356751214361968640000 * 591907563471350242872393728 := rfl
  have hBridge57 : ((q11EdgeS004G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P00AtanValue.lo)) = N3.frac (778908295325207009053359896487) (2959537817356751214361968640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778855082273 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320656545503 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.hi) - (1 : Rat)) = N3.frac (-320656545503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (165263593475969629479 : Int) * (-320656545503 : Int) * (94705210155416038859582996480000 : Int) = (-52992852981416549432079013682937 : Int) * 86133886866642605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.hi) - (1 : Rat))) = N3.frac (-52992852981416549432079013682937) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8704522992225738865770496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (170032044915 : Int) * (8704522992225738865770496 : Int) = (7161573385303584641015625 : Int) * 17226777373328521 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P00AtanValue.hi) = N3.frac (7161573385303584641015625) (8704522992225738865770496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8704522992225738865770496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52992852981416549432079013682937 : Int) * 8704522992225738865770496 + (7161573385303584641015625 : Int) * 94705210155416038859582996480000) * (94705210155416038859582996480000 : Int) = (24925065450686451462170986317063 : Int) * 94705210155416038859582996480000 * 8704522992225738865770496 := rfl
  have hBridge77 : ((q11EdgeS004G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P00AtanValue.hi)) = N3.frac (24925065450686451462170986317063) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2959537817356751214361968640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (289375835192 : Int) * 2959537817356751214361968640000 ≤ (778908295325207009053359896487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1329053332669208027067855142912 rfl
  have hInt80 : (778908295325207009053359896487 : Int) * 1099511627776 < ((289375835192 : Int)+1) * 2959537817356751214361968640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1630484484687543187294113497087 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P00AtanValue.lo))) = N3.frac (289375835192) 1099511627776 := root129_rdn_cert (289375835192 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (94705210155416038859582996480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((289375835196 : Int)-1) * 94705210155416038859582996480000 < (24925065450686451462170986317063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66087306070431516492617259941887 rfl
  have hInt84 : (24925065450686451462170986317063 : Int) * 1099511627776 ≤ (289375835196 : Int) * 94705210155416038859582996480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28617904084984522366965736538112 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P00AtanValue.hi))) = N3.frac (289375835196) 1099511627776 := root129_rup_cert (289375835196 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P00.g.lo = N3.frac (36171979399) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (289375835192 : Int) * 137438953472 = (36171979399 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P00AtanValue.lo))) = q11EdgeS004G010082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P00.g.hi = N3.frac (72343958799) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (289375835196 : Int) * 274877906944 = (72343958799 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P00AtanValue.hi))) = q11EdgeS004G010082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P00.l.lo = N3.frac (24339221321) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (24339221321 : Int) * 34359738368 = (24339221321 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.lo) = q11EdgeS004G010082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P00.l.hi = N3.frac (778855082273) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778855082273 : Int) * 1099511627776 = (778855082273 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P00LogValue.hi) = q11EdgeS004G010082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P00.a.lo = N3.frac (680128179659) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (680128179659 : Int) * 549755813888 = (680128179659 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G010082P00AtanValue.lo = q11EdgeS004G010082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P00.a.hi = N3.frac (170032044915) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (170032044915 : Int) * 137438953472 = (170032044915 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G010082P00AtanValue.hi = q11EdgeS004G010082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P00_exact : edge (q11EdgeS004G010082X - pinnedEdge 0) q11EdgeS004G010082Y = q11EdgeS004G010082P00 := by
  rw [q11EdgeS004G010082P00U_exact]
  exact q11EdgeS004G010082P00AtU_exact

end Li2Lean.P0.Q11Data
end
