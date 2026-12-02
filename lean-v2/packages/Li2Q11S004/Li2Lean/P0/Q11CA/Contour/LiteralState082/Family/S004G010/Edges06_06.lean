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
def q11EdgeS004G010082P06U : Rat := ((100663178325987675729 : Rat) / 86133886866642605000)
def q11EdgeS004G010082P06LogArgument : Rat := ((13414278878295882842986240751195655681441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082P06AtanArgument : Rat := ((33554392775329225243 : Rat) / 19093929831250000000)
theorem q11EdgeS004G010082P06U_exact : q11EdgeS004G010082X - pinnedEdge 6 = q11EdgeS004G010082P06U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (32 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (100663178325987675729 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 6) = N3.frac (100663178325987675729) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P06U = N3.frac (100663178325987675729) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (100663178325987675729 : Int) * 86133886866642605000 = (100663178325987675729 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 6) = q11EdgeS004G010082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P06LogArgument_exact : q11EdgeS004G010082P06U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P06LogArgument := by
  have hBridge1 : q11EdgeS004G010082P06U = N3.frac (100663178325987675729) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100663178325987675729 : Int) * (100663178325987675729 : Int) * (7419046466755587434695464801186025000000 : Int) = (10133075470689594961697178251195655681441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082P06U * q11EdgeS004G010082P06U) = N3.frac (10133075470689594961697178251195655681441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06U ^ 2) = (q11EdgeS004G010082P06U * q11EdgeS004G010082P06U) := pow_two q11EdgeS004G010082P06U
  have hBridge8 : (q11EdgeS004G010082P06U ^ 2) = N3.frac (10133075470689594961697178251195655681441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((10133075470689594961697178251195655681441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (13414278878295882842986240751195655681441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P06U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (13414278878295882842986240751195655681441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P06LogArgument = N3.frac (13414278878295882842986240751195655681441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13414278878295882842986240751195655681441 : Int) * 7419046466755587434695464801186025000000 = (13414278878295882842986240751195655681441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082P06U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P06AtanArgument_exact : q11EdgeS004G010082P06U / q11EdgeS004G010082Y = q11EdgeS004G010082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P06U = N3.frac (100663178325987675729) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (100663178325987675729 : Int) * 17226777373328521 * (19093929831250000000 : Int) = (33554392775329225243 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P06U / q11EdgeS004G010082Y) = N3.frac (33554392775329225243) (19093929831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P06AtanArgument = N3.frac (33554392775329225243) (19093929831250000000) := rfl
  have hInt10 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33554392775329225243 : Int) * 19093929831250000000 = (33554392775329225243 : Int) * 19093929831250000000 := rfl
  have hBridge13 : (q11EdgeS004G010082P06U / q11EdgeS004G010082Y) = q11EdgeS004G010082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P06LogK : Int := 1
def q11EdgeS004G010082P06LogDown : Rat := ((994006148297 : Rat) / 1099511627776)
def q11EdgeS004G010082P06LogUp : Rat := ((497003074149 : Rat) / 549755813888)
def q11EdgeS004G010082P06LogY : Rat := ((-105505479479 : Rat) / 2093517776073)
theorem q11EdgeS004G010082P06LogK_exact : logRed q11EdgeS004G010082P06LogArgument = q11EdgeS004G010082P06LogK := by
  have hBridge1 : q11EdgeS004G010082P06LogArgument = N3.frac (13414278878295882842986240751195655681441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2983907553613036118150544250623415368161 : Int) * 13414278878295882842986240751195655681441 + (-5395163414945293638341227227608382208334 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P06LogArgument.num = (13414278878295882842986240751195655681441 : Int) ∧ q11EdgeS004G010082P06LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (2983907553613036118150544250623415368161) (-5395163414945293638341227227608382208334) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13414278878295882842986240751195655681441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13414278878295882842986240751195655681441 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13414278878295882842986240751195655681441 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14838092933511174869390929602372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13414278878295882842986240751195655681441 : Int) * 1 * (14838092933511174869390929602372050000000 : Int) = (13414278878295882842986240751195655681441 : Int) * 7419046466755587434695464801186025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P06LogArgument / pow2z (1 : Int)) = N3.frac (13414278878295882842986240751195655681441) (14838092933511174869390929602372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14838092933511174869390929602372050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14838092933511174869390929602372049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13414278878295882842986240751195655681441 : Int) * 3 ≤ (4 : Int) * 14838092933511174869390929602372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19109535099157050948604996155901232955677 rfl
  have hBridge42 : (q11EdgeS004G010082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14838092933511174869390929602372050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14838092933511174869390929602372049999999 rfl
  have hInt45 : (2 : Int) * 14838092933511174869390929602372050000000 ≤ (13414278878295882842986240751195655681441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10566650767865298790176863048842867044323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13414278878295882842986240751195655681441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G010082P06LogDown_exact : rdn (q11EdgeS004G010082P06LogArgument / pow2z q11EdgeS004G010082P06LogK) = q11EdgeS004G010082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogArgument = N3.frac (13414278878295882842986240751195655681441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14838092933511174869390929602372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13414278878295882842986240751195655681441 : Int) * 1 * (14838092933511174869390929602372050000000 : Int) = (13414278878295882842986240751195655681441 : Int) * 7419046466755587434695464801186025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P06LogArgument / pow2z q11EdgeS004G010082P06LogK) = N3.frac (13414278878295882842986240751195655681441) (14838092933511174869390929602372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14838092933511174869390929602372050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994006148297 : Int) * 14838092933511174869390929602372050000000 ≤ (13414278878295882842986240751195655681441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3944893520292216716041221292917573305216 rfl
  have hInt18 : (13414278878295882842986240751195655681441 : Int) * 1099511627776 < ((994006148297 : Int)+1) * 14838092933511174869390929602372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10893199413218958153349708309454476694783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P06LogArgument / pow2z q11EdgeS004G010082P06LogK)) = N3.frac (994006148297) 1099511627776 := root129_rdn_cert (994006148297 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P06LogDown = N3.frac (994006148297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994006148297 : Int) * 1099511627776 = (994006148297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P06LogArgument / pow2z q11EdgeS004G010082P06LogK)) = q11EdgeS004G010082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P06LogUp_exact : rup (q11EdgeS004G010082P06LogArgument / pow2z q11EdgeS004G010082P06LogK) = q11EdgeS004G010082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogArgument = N3.frac (13414278878295882842986240751195655681441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14838092933511174869390929602372050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13414278878295882842986240751195655681441 : Int) * 1 * (14838092933511174869390929602372050000000 : Int) = (13414278878295882842986240751195655681441 : Int) * 7419046466755587434695464801186025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P06LogArgument / pow2z q11EdgeS004G010082P06LogK) = N3.frac (13414278878295882842986240751195655681441) (14838092933511174869390929602372050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14838092933511174869390929602372050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994006148298 : Int)-1) * 14838092933511174869390929602372050000000 < (13414278878295882842986240751195655681441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3944893520292216716041221292917573305215 rfl
  have hInt18 : (13414278878295882842986240751195655681441 : Int) * 1099511627776 ≤ (994006148298 : Int) * 14838092933511174869390929602372050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10893199413218958153349708309454476694784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P06LogArgument / pow2z q11EdgeS004G010082P06LogK)) = N3.frac (994006148298) 1099511627776 := root129_rup_cert (994006148298 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P06LogUp = N3.frac (497003074149) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994006148298 : Int) * 549755813888 = (497003074149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P06LogArgument / pow2z q11EdgeS004G010082P06LogK)) = q11EdgeS004G010082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P06LogY_exact : logCoordinate q11EdgeS004G010082P06LogDown = q11EdgeS004G010082P06LogY := by
  have hBridge1 : q11EdgeS004G010082P06LogDown = N3.frac (994006148297) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((994006148297 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-105505479479 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P06LogDown - (1 : Rat)) = N3.frac (-105505479479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((994006148297 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2093517776073 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P06LogDown + (1 : Rat)) = N3.frac (2093517776073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-105505479479 : Int) * 1099511627776 * (2093517776073 : Int) = (-105505479479 : Int) * 1099511627776 * (2093517776073 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P06LogDown - (1 : Rat)) / (q11EdgeS004G010082P06LogDown + (1 : Rat))) = N3.frac (-105505479479) (2093517776073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P06LogDown = ((q11EdgeS004G010082P06LogDown - (1 : Rat)) / (q11EdgeS004G010082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P06LogDown = N3.frac (-105505479479) (2093517776073) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt23 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-105505479479 : Int) * 2093517776073 = (-105505479479 : Int) * 2093517776073 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P06LogDown = q11EdgeS004G010082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P06LogH0 : Rat := ((207717974865310487808190146842345314160853842612933175346203135780264105981288530402770037476133416459700702632163557360625476 : Rat) / 207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955)
def q11EdgeS004G010082P06LogH1 : Rat := ((15808619577629686214763102743537596366291180173754942524368655239543259305377916062572232325089241881 : Rat) / 47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395)
def q11EdgeS004G010082P06LogH2 : Rat := ((2164801586962048312864635891708792602621583618246847756177760818324775442976 : Rat) / 10804368593657454848129479120407712375158211630283493194527960214914311733755)
def q11EdgeS004G010082P06LogH3 : Rat := ((70572722977700398846961307882569550390545031508445 : Rat) / 493033105677568172002064453638173218167187673933519)
def q11EdgeS004G010082P06LogH4 : Rat := ((1789302448958180766493244 : Rat) / 16070327822023345828104873)
def q11EdgeS004G010082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P06LogP1 : Rat := ((11131406200093690111441 : Rat) / 4382816678733639771301329)
def q11EdgeS004G010082P06LogP2 : Rat := ((123908203991484245374754854505381826999096481 : Rat) / 19209082039385772935145368323565190318202117166241)
def q11EdgeS004G010082P06LogP3 : Rat := ((1379272550153281449607283830885461773551734927307383731911200939121 : Rat) / 84189885145382765050359577561618537988245804911299946970347741934397234289)
def q11EdgeS004G010082P06LogP4 : Rat := ((15353243016395272277434880000923725123777754501856768130893800799082232834102390346583361 : Rat) / 368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081)
def q11EdgeS004G010082P06LogP5 : Rat := ((170903184504247482528913571388316771346822469873833929622389365804072458351172988583528335669014077705686333201 : Rat) / 1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649)
def q11EdgeS004G010082P06LogP6 : Rat := ((1902392767606336291758564938792029529142030698845801334832751011401768758870365645585776761955204242966169808879720832356992348252641 : Rat) / 7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521)
theorem q11EdgeS004G010082P06LogH6_exact : hsum (q11EdgeS004G010082P06LogY ^ 2) 6 0 = q11EdgeS004G010082P06LogH6 := by
  have hBridge1 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt2 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge6 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge8 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P06LogH5_exact : hsum (q11EdgeS004G010082P06LogY ^ 2) 5 1 = q11EdgeS004G010082P06LogH5 := by
  have hBridge1 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt2 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge6 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge8 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11131406200093690111441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4382816678733639771301329 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH6)) = q11EdgeS004G010082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 5 0 q11EdgeS004G010082P06LogH6 q11EdgeS004G010082P06LogH5 q11EdgeS004G010082P06LogH6_exact hBridge32
theorem q11EdgeS004G010082P06LogH4_exact : hsum (q11EdgeS004G010082P06LogY ^ 2) 4 2 = q11EdgeS004G010082P06LogH4 := by
  have hBridge1 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt2 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge6 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge8 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogH4 = N3.frac (1789302448958180766493244) (16070327822023345828104873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48210983466070037484314619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11131406200093690111441 : Int) * (1 : Int) * (48210983466070037484314619 : Int) = (11131406200093690111441 : Int) * 4382816678733639771301329 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH5) = N3.frac (11131406200093690111441) (48210983466070037484314619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48210983466070037484314619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16070327822023345828104873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48210983466070037484314619 + (11131406200093690111441 : Int) * 9) * (16070327822023345828104873 : Int) = (1789302448958180766493244 : Int) * 9 * 48210983466070037484314619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH5)) = N3.frac (1789302448958180766493244) (16070327822023345828104873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16070327822023345828104873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16070327822023345828104873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1789302448958180766493244 : Int) * 16070327822023345828104873 = (1789302448958180766493244 : Int) * 16070327822023345828104873 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH5)) = q11EdgeS004G010082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 4 1 q11EdgeS004G010082P06LogH5 q11EdgeS004G010082P06LogH4 q11EdgeS004G010082P06LogH5_exact hBridge32
theorem q11EdgeS004G010082P06LogH3_exact : hsum (q11EdgeS004G010082P06LogY ^ 2) 3 3 = q11EdgeS004G010082P06LogH3 := by
  have hBridge1 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt2 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge6 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge8 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogH3 = N3.frac (70572722977700398846961307882569550390545031508445) (493033105677568172002064453638173218167187673933519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P06LogH4 = N3.frac (1789302448958180766493244) (16070327822023345828104873) := rfl
  have hInt19 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16070327822023345828104873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70433300811081167428866350519739031166741096276217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11131406200093690111441 : Int) * (1789302448958180766493244 : Int) * (70433300811081167428866350519739031166741096276217 : Int) = (19917452374175916870708194690074174829133604604 : Int) * 4382816678733639771301329 * 16070327822023345828104873 := rfl
  have hBridge23 : ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH4) = N3.frac (19917452374175916870708194690074174829133604604) (70433300811081167428866350519739031166741096276217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70433300811081167428866350519739031166741096276217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493033105677568172002064453638173218167187673933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70433300811081167428866350519739031166741096276217 + (19917452374175916870708194690074174829133604604 : Int) * 7) * (493033105677568172002064453638173218167187673933519 : Int) = (70572722977700398846961307882569550390545031508445 : Int) * 7 * 70433300811081167428866350519739031166741096276217 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH4)) = N3.frac (70572722977700398846961307882569550390545031508445) (493033105677568172002064453638173218167187673933519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493033105677568172002064453638173218167187673933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493033105677568172002064453638173218167187673933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70572722977700398846961307882569550390545031508445 : Int) * 493033105677568172002064453638173218167187673933519 = (70572722977700398846961307882569550390545031508445 : Int) * 493033105677568172002064453638173218167187673933519 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH4)) = q11EdgeS004G010082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 3 2 q11EdgeS004G010082P06LogH4 q11EdgeS004G010082P06LogH3 q11EdgeS004G010082P06LogH4_exact hBridge32
theorem q11EdgeS004G010082P06LogH2_exact : hsum (q11EdgeS004G010082P06LogY ^ 2) 2 4 = q11EdgeS004G010082P06LogH2 := by
  have hBridge1 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt2 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge6 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge8 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogH2 = N3.frac (2164801586962048312864635891708792602621583618246847756177760818324775442976) (10804368593657454848129479120407712375158211630283493194527960214914311733755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P06LogH3 = N3.frac (70572722977700398846961307882569550390545031508445) (493033105677568172002064453638173218167187673933519) := rfl
  have hInt19 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493033105677568172002064453638173218167187673933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2160873718731490969625895824081542475031642326056698638905592042982862346751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11131406200093690111441 : Int) * (70572722977700398846961307882569550390545031508445 : Int) * (2160873718731490969625895824081542475031642326056698638905592042982862346751 : Int) = (785573646111468647748013525450025517988258438029823454433755068382619245 : Int) * 4382816678733639771301329 * 493033105677568172002064453638173218167187673933519 := rfl
  have hBridge23 : ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH3) = N3.frac (785573646111468647748013525450025517988258438029823454433755068382619245) (2160873718731490969625895824081542475031642326056698638905592042982862346751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2160873718731490969625895824081542475031642326056698638905592042982862346751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10804368593657454848129479120407712375158211630283493194527960214914311733755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2160873718731490969625895824081542475031642326056698638905592042982862346751 + (785573646111468647748013525450025517988258438029823454433755068382619245 : Int) * 5) * (10804368593657454848129479120407712375158211630283493194527960214914311733755 : Int) = (2164801586962048312864635891708792602621583618246847756177760818324775442976 : Int) * 5 * 2160873718731490969625895824081542475031642326056698638905592042982862346751 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH3)) = N3.frac (2164801586962048312864635891708792602621583618246847756177760818324775442976) (10804368593657454848129479120407712375158211630283493194527960214914311733755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10804368593657454848129479120407712375158211630283493194527960214914311733755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10804368593657454848129479120407712375158211630283493194527960214914311733755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2164801586962048312864635891708792602621583618246847756177760818324775442976 : Int) * 10804368593657454848129479120407712375158211630283493194527960214914311733755 = (2164801586962048312864635891708792602621583618246847756177760818324775442976 : Int) * 10804368593657454848129479120407712375158211630283493194527960214914311733755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH3)) = q11EdgeS004G010082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 2 3 q11EdgeS004G010082P06LogH3 q11EdgeS004G010082P06LogH2 q11EdgeS004G010082P06LogH3_exact hBridge32
theorem q11EdgeS004G010082P06LogH1_exact : hsum (q11EdgeS004G010082P06LogY ^ 2) 1 5 = q11EdgeS004G010082P06LogH1 := by
  have hBridge1 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt2 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge6 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge8 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogH1 = N3.frac (15808619577629686214763102743537596366291180173754942524368655239543259305377916062572232325089241881) (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P06LogH2 = N3.frac (2164801586962048312864635891708792602621583618246847756177760818324775442976) (10804368593657454848129479120407712375158211630283493194527960214914311733755) := rfl
  have hInt19 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10804368593657454848129479120407712375158211630283493194527960214914311733755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11131406200093690111441 : Int) * (2164801586962048312864635891708792602621583618246847756177760818324775442976 : Int) * (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 : Int) = (24097285807082004256451075684779696341978117328830566841518662242540734186825484417383721580688416 : Int) * 4382816678733639771301329 * 10804368593657454848129479120407712375158211630283493194527960214914311733755 := rfl
  have hBridge23 : ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH2) = N3.frac (24097285807082004256451075684779696341978117328830566841518662242540734186825484417383721580688416) (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 + (24097285807082004256451075684779696341978117328830566841518662242540734186825484417383721580688416 : Int) * 3) * (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 : Int) = (15808619577629686214763102743537596366291180173754942524368655239543259305377916062572232325089241881 : Int) * 3 * 47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH2)) = N3.frac (15808619577629686214763102743537596366291180173754942524368655239543259305377916062572232325089241881) (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15808619577629686214763102743537596366291180173754942524368655239543259305377916062572232325089241881 : Int) * 47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 = (15808619577629686214763102743537596366291180173754942524368655239543259305377916062572232325089241881 : Int) * 47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH2)) = q11EdgeS004G010082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 1 4 q11EdgeS004G010082P06LogH2 q11EdgeS004G010082P06LogH1 q11EdgeS004G010082P06LogH2_exact hBridge32
theorem q11EdgeS004G010082P06LogH0_exact : hsum (q11EdgeS004G010082P06LogY ^ 2) 0 6 = q11EdgeS004G010082P06LogH0 := by
  have hBridge1 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt2 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge6 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge8 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P06LogH0 = N3.frac (207717974865310487808190146842345314160853842612933175346203135780264105981288530402770037476133416459700702632163557360625476) (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P06LogH1 = N3.frac (15808619577629686214763102743537596366291180173754942524368655239543259305377916062572232325089241881) (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395) := rfl
  have hInt19 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11131406200093690111441 : Int) * (15808619577629686214763102743537596366291180173754942524368655239543259305377916062572232325089241881 : Int) * (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 : Int) = (175972165981349581765025033062742426680288084237583941822735410327646970967651544716257352057861539003112815812101094460521 : Int) * 4382816678733639771301329 * 47353566875467812631519955003558450009847606169278335872581409731902155713573271734464545810525660395 := rfl
  have hBridge23 : ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH1) = N3.frac (175972165981349581765025033062742426680288084237583941822735410327646970967651544716257352057861539003112815812101094460521) (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 + (175972165981349581765025033062742426680288084237583941822735410327646970967651544716257352057861539003112815812101094460521 : Int) * 1) * (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 : Int) = (207717974865310487808190146842345314160853842612933175346203135780264105981288530402770037476133416459700702632163557360625476 : Int) * 1 * 207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH1)) = N3.frac (207717974865310487808190146842345314160853842612933175346203135780264105981288530402770037476133416459700702632163557360625476) (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207717974865310487808190146842345314160853842612933175346203135780264105981288530402770037476133416459700702632163557360625476 : Int) * 207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 = (207717974865310487808190146842345314160853842612933175346203135780264105981288530402770037476133416459700702632163557360625476 : Int) * 207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P06LogY ^ 2) * q11EdgeS004G010082P06LogH1)) = q11EdgeS004G010082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 0 5 q11EdgeS004G010082P06LogH1 q11EdgeS004G010082P06LogH0 q11EdgeS004G010082P06LogH1_exact hBridge32
theorem q11EdgeS004G010082P06LogP0_exact : (q11EdgeS004G010082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P06LogP0 := by
  have hBridge1 : q11EdgeS004G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P06LogP1_exact : (q11EdgeS004G010082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P06LogP1 := by
  have hBridge1 : q11EdgeS004G010082P06LogP1 = N3.frac (11131406200093690111441) (4382816678733639771301329) := rfl
  have hBridge2 : q11EdgeS004G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt4 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge8 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge10 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11131406200093690111441 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 1 * 4382816678733639771301329 := rfl
  have hBridge15 : (q11EdgeS004G010082P06LogP0 * (q11EdgeS004G010082P06LogY ^ 2)) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11131406200093690111441 : Int) * 4382816678733639771301329 = (11131406200093690111441 : Int) * 4382816678733639771301329 := rfl
  have hBridge19 : (q11EdgeS004G010082P06LogP0 * (q11EdgeS004G010082P06LogY ^ 2)) = q11EdgeS004G010082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 0 q11EdgeS004G010082P06LogP0 q11EdgeS004G010082P06LogP1 q11EdgeS004G010082P06LogP0_exact hBridge19
theorem q11EdgeS004G010082P06LogP2_exact : (q11EdgeS004G010082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P06LogP2 := by
  have hBridge1 : q11EdgeS004G010082P06LogP2 = N3.frac (123908203991484245374754854505381826999096481) (19209082039385772935145368323565190318202117166241) := rfl
  have hBridge2 : q11EdgeS004G010082P06LogP1 = N3.frac (11131406200093690111441) (4382816678733639771301329) := rfl
  have hBridge3 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt4 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge8 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge10 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge9.trans hBridge8
  have hInt11 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19209082039385772935145368323565190318202117166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11131406200093690111441 : Int) * (11131406200093690111441 : Int) * (19209082039385772935145368323565190318202117166241 : Int) = (123908203991484245374754854505381826999096481 : Int) * 4382816678733639771301329 * 4382816678733639771301329 := rfl
  have hBridge15 : (q11EdgeS004G010082P06LogP1 * (q11EdgeS004G010082P06LogY ^ 2)) = N3.frac (123908203991484245374754854505381826999096481) (19209082039385772935145368323565190318202117166241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19209082039385772935145368323565190318202117166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19209082039385772935145368323565190318202117166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123908203991484245374754854505381826999096481 : Int) * 19209082039385772935145368323565190318202117166241 = (123908203991484245374754854505381826999096481 : Int) * 19209082039385772935145368323565190318202117166241 := rfl
  have hBridge19 : (q11EdgeS004G010082P06LogP1 * (q11EdgeS004G010082P06LogY ^ 2)) = q11EdgeS004G010082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 1 q11EdgeS004G010082P06LogP1 q11EdgeS004G010082P06LogP2 q11EdgeS004G010082P06LogP1_exact hBridge19
theorem q11EdgeS004G010082P06LogP3_exact : (q11EdgeS004G010082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P06LogP3 := by
  have hBridge1 : q11EdgeS004G010082P06LogP3 = N3.frac (1379272550153281449607283830885461773551734927307383731911200939121) (84189885145382765050359577561618537988245804911299946970347741934397234289) := rfl
  have hBridge2 : q11EdgeS004G010082P06LogP2 = N3.frac (123908203991484245374754854505381826999096481) (19209082039385772935145368323565190318202117166241) := rfl
  have hBridge3 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt4 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge8 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge10 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge9.trans hBridge8
  have hInt11 : (19209082039385772935145368323565190318202117166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84189885145382765050359577561618537988245804911299946970347741934397234289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123908203991484245374754854505381826999096481 : Int) * (11131406200093690111441 : Int) * (84189885145382765050359577561618537988245804911299946970347741934397234289 : Int) = (1379272550153281449607283830885461773551734927307383731911200939121 : Int) * 19209082039385772935145368323565190318202117166241 * 4382816678733639771301329 := rfl
  have hBridge15 : (q11EdgeS004G010082P06LogP2 * (q11EdgeS004G010082P06LogY ^ 2)) = N3.frac (1379272550153281449607283830885461773551734927307383731911200939121) (84189885145382765050359577561618537988245804911299946970347741934397234289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84189885145382765050359577561618537988245804911299946970347741934397234289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84189885145382765050359577561618537988245804911299946970347741934397234289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1379272550153281449607283830885461773551734927307383731911200939121 : Int) * 84189885145382765050359577561618537988245804911299946970347741934397234289 = (1379272550153281449607283830885461773551734927307383731911200939121 : Int) * 84189885145382765050359577561618537988245804911299946970347741934397234289 := rfl
  have hBridge19 : (q11EdgeS004G010082P06LogP2 * (q11EdgeS004G010082P06LogY ^ 2)) = q11EdgeS004G010082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 2 q11EdgeS004G010082P06LogP2 q11EdgeS004G010082P06LogP3 q11EdgeS004G010082P06LogP2_exact hBridge19
theorem q11EdgeS004G010082P06LogP4_exact : (q11EdgeS004G010082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P06LogP4 := by
  have hBridge1 : q11EdgeS004G010082P06LogP4 = N3.frac (15353243016395272277434880000923725123777754501856768130893800799082232834102390346583361) (368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081) := rfl
  have hBridge2 : q11EdgeS004G010082P06LogP3 = N3.frac (1379272550153281449607283830885461773551734927307383731911200939121) (84189885145382765050359577561618537988245804911299946970347741934397234289) := rfl
  have hBridge3 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt4 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge8 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge10 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge9.trans hBridge8
  have hInt11 : (84189885145382765050359577561618537988245804911299946970347741934397234289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1379272550153281449607283830885461773551734927307383731911200939121 : Int) * (11131406200093690111441 : Int) * (368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081 : Int) = (15353243016395272277434880000923725123777754501856768130893800799082232834102390346583361 : Int) * 84189885145382765050359577561618537988245804911299946970347741934397234289 * 4382816678733639771301329 := rfl
  have hBridge15 : (q11EdgeS004G010082P06LogP3 * (q11EdgeS004G010082P06LogY ^ 2)) = N3.frac (15353243016395272277434880000923725123777754501856768130893800799082232834102390346583361) (368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15353243016395272277434880000923725123777754501856768130893800799082232834102390346583361 : Int) * 368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081 = (15353243016395272277434880000923725123777754501856768130893800799082232834102390346583361 : Int) * 368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081 := rfl
  have hBridge19 : (q11EdgeS004G010082P06LogP3 * (q11EdgeS004G010082P06LogY ^ 2)) = q11EdgeS004G010082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 3 q11EdgeS004G010082P06LogP3 q11EdgeS004G010082P06LogP4 q11EdgeS004G010082P06LogP3_exact hBridge19
theorem q11EdgeS004G010082P06LogP5_exact : (q11EdgeS004G010082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P06LogP5 := by
  have hBridge1 : q11EdgeS004G010082P06LogP5 = N3.frac (170903184504247482528913571388316771346822469873833929622389365804072458351172988583528335669014077705686333201) (1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649) := rfl
  have hBridge2 : q11EdgeS004G010082P06LogP4 = N3.frac (15353243016395272277434880000923725123777754501856768130893800799082232834102390346583361) (368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081) := rfl
  have hBridge3 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt4 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge8 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge10 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge9.trans hBridge8
  have hInt11 : (368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15353243016395272277434880000923725123777754501856768130893800799082232834102390346583361 : Int) * (11131406200093690111441 : Int) * (1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649 : Int) = (170903184504247482528913571388316771346822469873833929622389365804072458351172988583528335669014077705686333201 : Int) * 368988832795853085440415233793961948128682645474896123682452543365471343222648870658165292030070081 * 4382816678733639771301329 := rfl
  have hBridge15 : (q11EdgeS004G010082P06LogP4 * (q11EdgeS004G010082P06LogY ^ 2)) = N3.frac (170903184504247482528913571388316771346822469873833929622389365804072458351172988583528335669014077705686333201) (1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170903184504247482528913571388316771346822469873833929622389365804072458351172988583528335669014077705686333201 : Int) * 1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649 = (170903184504247482528913571388316771346822469873833929622389365804072458351172988583528335669014077705686333201 : Int) * 1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649 := rfl
  have hBridge19 : (q11EdgeS004G010082P06LogP4 * (q11EdgeS004G010082P06LogY ^ 2)) = q11EdgeS004G010082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 4 q11EdgeS004G010082P06LogP4 q11EdgeS004G010082P06LogP5 q11EdgeS004G010082P06LogP4_exact hBridge19
theorem q11EdgeS004G010082P06LogP6_exact : (q11EdgeS004G010082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P06LogP6 := by
  have hBridge1 : q11EdgeS004G010082P06LogP6 = N3.frac (1902392767606336291758564938792029529142030698845801334832751011401768758870365645585776761955204242966169808879720832356992348252641) (7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521) := rfl
  have hBridge2 : q11EdgeS004G010082P06LogP5 = N3.frac (170903184504247482528913571388316771346822469873833929622389365804072458351172988583528335669014077705686333201) (1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649) := rfl
  have hBridge3 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hInt4 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge8 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge10 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge9.trans hBridge8
  have hInt11 : (1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170903184504247482528913571388316771346822469873833929622389365804072458351172988583528335669014077705686333201 : Int) * (11131406200093690111441 : Int) * (7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521 : Int) = (1902392767606336291758564938792029529142030698845801334832751011401768758870365645585776761955204242966169808879720832356992348252641 : Int) * 1617210410644123155011104845267136922603949775548277335618548574311193187093409445647172312655134194187253946620920438437649 * 4382816678733639771301329 := rfl
  have hBridge15 : (q11EdgeS004G010082P06LogP5 * (q11EdgeS004G010082P06LogY ^ 2)) = N3.frac (1902392767606336291758564938792029529142030698845801334832751011401768758870365645585776761955204242966169808879720832356992348252641) (7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1902392767606336291758564938792029529142030698845801334832751011401768758870365645585776761955204242966169808879720832356992348252641 : Int) * 7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521 = (1902392767606336291758564938792029529142030698845801334832751011401768758870365645585776761955204242966169808879720832356992348252641 : Int) * 7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521 := rfl
  have hBridge19 : (q11EdgeS004G010082P06LogP5 * (q11EdgeS004G010082P06LogY ^ 2)) = q11EdgeS004G010082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06LogY ^ 2) 5 q11EdgeS004G010082P06LogP5 q11EdgeS004G010082P06LogP6 q11EdgeS004G010082P06LogP5_exact hBridge19
def q11EdgeS004G010082P06LogPositive : QI := ⟨((325603429025 : Rat) / 549755813888), ((162801714513 : Rat) / 274877906944)⟩
theorem q11EdgeS004G010082P06LogPositive_exact : logPos q11EdgeS004G010082P06LogArgument q11EdgeS004G010082P06LogK = q11EdgeS004G010082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P06LogArgument q11EdgeS004G010082P06LogK q11EdgeS004G010082P06LogDown q11EdgeS004G010082P06LogUp q11EdgeS004G010082P06LogY q11EdgeS004G010082P06LogH0 q11EdgeS004G010082P06LogP6 q11EdgeS004G010082P06LogPositive
    q11EdgeS004G010082P06LogDown_exact q11EdgeS004G010082P06LogUp_exact q11EdgeS004G010082P06LogY_exact q11EdgeS004G010082P06LogH0_exact q11EdgeS004G010082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P06LogDown = N3.frac (994006148297) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P06LogUp = N3.frac (497003074149) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082P06LogY = N3.frac (-105505479479) (2093517776073) := rfl
  have hBridge7 : q11EdgeS004G010082P06LogH0 = N3.frac (207717974865310487808190146842345314160853842612933175346203135780264105981288530402770037476133416459700702632163557360625476) (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955) := rfl
  have hBridge8 : q11EdgeS004G010082P06LogP6 = N3.frac (1902392767606336291758564938792029529142030698845801334832751011401768758870365645585776761955204242966169808879720832356992348252641) (7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (994006148297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 994006148296 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2093517776073 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093517776072 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-105505479479 : Int) * 1 < (0 : Int) * 2093517776073 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105505479478 rfl
  have hBridge16 : q11EdgeS004G010082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082P06LogY) = N3.frac (105505479479) (2093517776073) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-105505479479) (2093517776073))
  have hInt18 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-105505479479 : Int) * (207717974865310487808190146842345314160853842612933175346203135780264105981288530402770037476133416459700702632163557360625476 : Int) * (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 : Int) = (-21915384534571453460410485225805060191429773196917116871487143662630105286809118202387521793694255122555113312039613486483110560722607004 : Int) * 2093517776073 * 207542002699329138226425121809282571734173554528695591404380400369936459010320878858053780124075554920697589816351456266164955 := rfl
  have hBridge22 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0) = N3.frac (-21915384534571453460410485225805060191429773196917116871487143662630105286809118202387521793694255122555113312039613486483110560722607004) (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21915384534571453460410485225805060191429773196917116871487143662630105286809118202387521793694255122555113312039613486483110560722607004 : Int) * (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 : Int) = (-43830769069142906920820970451610120382859546393834233742974287325260210573618236404775043587388510245110226624079226972966221121445214008 : Int) * 1 * 434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) = N3.frac (-43830769069142906920820970451610120382859546393834233742974287325260210573618236404775043587388510245110226624079226972966221121445214008) (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14838721604400883695944501125277518784245848236032710958641387925105733514072890195159994254203912966555091122214003881072357088882382777656266082877271806789033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105505479479 : Int) * (1902392767606336291758564938792029529142030698845801334832751011401768758870365645585776761955204242966169808879720832356992348252641 : Int) * (14838721604400883695944501125277518784245848236032710958641387925105733514072890195159994254203912966555091122214003881072357088882382777656266082877271806789033 : Int) = (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039 : Int) * 2093517776073 * 7087936760792741562279732460810544517013300242591654039498443303508088843147611138129747908632251025713257090269357289413669639055973744932357335521 := rfl
  have hBridge32 : ((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) = N3.frac (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039) (14838721604400883695944501125277518784245848236032710958641387925105733514072890195159994254203912966555091122214003881072357088882382777656266082877271806789033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2093517776073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-105505479479 : Int) * (-105505479479 : Int) * (4382816678733639771301329 : Int) = (11131406200093690111441 : Int) * 2093517776073 * 2093517776073 := rfl
  have hBridge37 : (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) = N3.frac (11131406200093690111441) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082P06LogY ^ 2) = (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogY) := pow_two q11EdgeS004G010082P06LogY
  have hBridge39 : (q11EdgeS004G010082P06LogY ^ 2) = N3.frac (11131406200093690111441) (4382816678733639771301329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4382816678733639771301329 - (11131406200093690111441 : Int) * 1) * (4382816678733639771301329 : Int) = (4371685272533546081189888 : Int) * 1 * 4382816678733639771301329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2)) = N3.frac (4371685272533546081189888) (4382816678733639771301329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14838721604400883695944501125277518784245848236032710958641387925105733514072890195159994254203912966555091122214003881072357088882382777656266082877271806789033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4382816678733639771301329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14801034461685067965269707378398045567240727704377641166364202347368178635201503753676769537365848259726311284768380435417333224144357597131821691785963976523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4371685272533546081189888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039 : Int) * 4382816678733639771301329 * (14801034461685067965269707378398045567240727704377641166364202347368178635201503753676769537365848259726311284768380435417333224144357597131821691785963976523776 : Int) = (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039 : Int) * 14838721604400883695944501125277518784245848236032710958641387925105733514072890195159994254203912966555091122214003881072357088882382777656266082877271806789033 * (4371685272533546081189888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))) = N3.frac (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039) (14801034461685067965269707378398045567240727704377641166364202347368178635201503753676769537365848259726311284768380435417333224144357597131821691785963976523776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14801034461685067965269707378398045567240727704377641166364202347368178635201503753676769537365848259726311284768380435417333224144357597131821691785963976523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039 : Int) * (7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888 : Int) = (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039 : Int) * 1 * 14801034461685067965269707378398045567240727704377641166364202347368178635201503753676769537365848259726311284768380435417333224144357597131821691785963976523776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2)))) = N3.frac (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039) (7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G010082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G010082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497003074149 : Int) * 1099511627776 - (994006148297 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G010082P06LogUp - q11EdgeS004G010082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994006148297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (994006148297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (994006148297 : Int) = (1 : Int) * 1099511627776 * (994006148297 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082P06LogUp - q11EdgeS004G010082P06LogDown) / q11EdgeS004G010082P06LogDown) = N3.frac (1) (994006148297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43830769069142906920820970451610120382859546393834233742974287325260210573618236404775043587388510245110226624079226972966221121445214008 : Int) * 7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888 - (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039 : Int) * 434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715) * (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) = (-287421491435086473656551614568413438035421008084155732759814409129588796333611558722502000240925112578533578542097197876445752158033441998186557724404602394131671 : Int) * 434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 * 7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) = N3.frac (-287421491435086473656551614568413438035421008084155732759814409129588796333611558722502000240925112578533578542097197876445752158033441998186557724404602394131671) (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-287421491435086473656551614568413438035421008084155732759814409129588796333611558722502000240925112578533578542097197876445752158033441998186557724404602394131671 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880) * (271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 : Int) = (160931859499337685278570974552621339864449530870229909652949744205631032202792151127067344460162542455997613712959202900463447287109210269460618099465070009715261090121367855321 : Int) * 2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) + ((q11EdgeS004G010082P06LogK : Rat) * L2.lo)) = N3.frac (160931859499337685278570974552621339864449530870229909652949744205631032202792151127067344460162542455997613712959202900463447287109210269460618099465070009715261090121367855321) (271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43830769069142906920820970451610120382859546393834233742974287325260210573618236404775043587388510245110226624079226972966221121445214008 : Int) * 7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888 + (200712861103688329580506229972211362535656552373463721717507619730565808813300661841576757092739869173520958861988738257489455400729036533054039 : Int) * 434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715) * (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) = (-287421491435086319107648564728399661045623929481406580304269081562523073852744366186829213999415494564430617132397934265307428426704983731305899163046471942521641 : Int) * 434492871932836100348833132531227379624565110811524192178497950612978722155607488861031593610385585742602190110099273213296576948170121715 * 7400517230842533982634853689199022783620363852188820583182101173684089317600751876838384768682924129863155642384190217708666612072178798565910845892981988261888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) = N3.frac (-287421491435086319107648564728399661045623929481406580304269081562523073852744366186829213999415494564430617132397934265307428426704983731305899163046471942521641) (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994006148297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-287421491435086319107648564728399661045623929481406580304269081562523073852744366186829213999415494564430617132397934265307428426704983731305899163046471942521641 : Int) * 994006148297 + (1 : Int) * 2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880) * (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) = (-287421491432219939318392914384167091451794263749473472219802220877232371477393428436093027445553122749959906875684799754519561263418746091101910949577905773986601 : Int) * 2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 * 994006148297 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) + ((q11EdgeS004G010082P06LogUp - q11EdgeS004G010082P06LogDown) / q11EdgeS004G010082P06LogDown)) = N3.frac (-287421491432219939318392914384167091451794263749473472219802220877232371477393428436093027445553122749959906875684799754519561263418746091101910949577905773986601) (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-287421491432219939318392914384167091451794263749473472219802220877232371477393428436093027445553122749959906875684799754519561263418746091101910949577905773986601 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880) * (271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 : Int) = (160931859499611059296382549423505350386046550352367960143491777242382695485257441124003889563488222168403433586993638545750341686459625417328057695686467930094227009202941157159 : Int) * 2849199133874375583314418670341623771693840083092695924525108951868374387276289472582778135942925789997314922317913233817836645647788837447875675668798065480826880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) + ((q11EdgeS004G010082P06LogUp - q11EdgeS004G010082P06LogDown) / q11EdgeS004G010082P06LogDown)) + ((q11EdgeS004G010082P06LogK : Rat) * L2.hi)) = N3.frac (160931859499611059296382549423505350386046550352367960143491777242382695485257441124003889563488222168403433586993638545750341686459625417328057695686467930094227009202941157159) (271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (651206858050 : Int) * 271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 ≤ (160931859499337685278570974552621339864449530870229909652949744205631032202792151127067344460162542455997613712959202900463447287109210269460618099465070009715261090121367855321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231512730500027187873537213949117210211563095738403640369320371196401091141277987985256656633431558939841671815932682753148006827429944844559947632517697068181404003674772996096 rfl
  have hInt115 : (160931859499337685278570974552621339864449530870229909652949744205631032202792151127067344460162542455997613712959202900463447287109210269460618099465070009715261090121367855321 : Int) * 1099511627776 < ((651206858050 : Int)+1) * 271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40208073130265283374557217960598801951011680252339608048067491187286346610138168076180772407756279614284583440521139746874561460208608531435275953450136019818595996325227003903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) + ((q11EdgeS004G010082P06LogK : Rat) * L2.lo))) = N3.frac (651206858050) 1099511627776 := root129_rdn_cert (651206858050 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((651206858052 : Int)-1) * 271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 < (160931859499611059296382549423505350386046550352367960143491777242382695485257441124003889563488222168403433586993638545750341686459625417328057695686467930094227009202941157159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260369838185404620165218218731650891964580771350806428739122235991575936141452591863079439241186271181169029186389063802718194792887636979310130364647924461189964034637125648383 rfl
  have hInt119 : (160931859499611059296382549423505350386046550352367960143491777242382695485257441124003889563488222168403433586993638545750341686459625417328057695686467930094227009202941157159 : Int) * 1099511627776 ≤ (651206858052 : Int) * 271720803630292471248094431909716012162574775990743248417387862383687437751416156061437429041187838554126255256453822500022568287638553375995223585967833088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11350965444887851082876213178065120197994004639936819678265626392111501609963564198357989800001567372957226070064758697304373494750916396685093221319908626810035965362874351616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) + ((q11EdgeS004G010082P06LogUp - q11EdgeS004G010082P06LogDown) / q11EdgeS004G010082P06LogDown)) + ((q11EdgeS004G010082P06LogK : Rat) * L2.hi))) = N3.frac (651206858052) 1099511627776 := root129_rup_cert (651206858052 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082P06LogPositive.lo = N3.frac (325603429025) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G010082P06LogPositive.hi = N3.frac (162801714513) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (651206858050 : Int) * 549755813888 = (325603429025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) + ((q11EdgeS004G010082P06LogK : Rat) * L2.lo))) = q11EdgeS004G010082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (651206858052 : Int) * 274877906944 = (162801714513 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082P06LogY * q11EdgeS004G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P06LogY) * q11EdgeS004G010082P06LogP6) / ((1 : Rat) - (q11EdgeS004G010082P06LogY ^ 2))))) + ((q11EdgeS004G010082P06LogUp - q11EdgeS004G010082P06LogDown) / q11EdgeS004G010082P06LogDown)) + ((q11EdgeS004G010082P06LogK : Rat) * L2.hi))) = q11EdgeS004G010082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082P06LogValue : QI := ⟨((325603429025 : Rat) / 549755813888), ((162801714513 : Rat) / 274877906944)⟩
theorem q11EdgeS004G010082P06LogValue_exact : logI q11EdgeS004G010082P06LogArgument = q11EdgeS004G010082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P06LogArgument q11EdgeS004G010082P06LogK q11EdgeS004G010082P06LogPositive q11EdgeS004G010082P06LogValue q11EdgeS004G010082P06LogK_exact q11EdgeS004G010082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P06LogArgument = N3.frac (13414278878295882842986240751195655681441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (13414278878295882842986240751195655681441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13414278878295882842986240751195655681440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P06LogPositive.lo = N3.frac (325603429025) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G010082P06LogPositive.hi = N3.frac (162801714513) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G010082P06LogValue.lo = N3.frac (325603429025) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G010082P06LogValue.hi = N3.frac (162801714513) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (325603429025 : Int) * 549755813888 = (325603429025 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G010082P06LogPositive.lo = q11EdgeS004G010082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (162801714513 : Int) * 274877906944 = (162801714513 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G010082P06LogPositive.hi = q11EdgeS004G010082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P06AtanMagnitude : Rat := ((33554392775329225243 : Rat) / 19093929831250000000)
def q11EdgeS004G010082P06AtanReduced : Rat := ((19093929831250000000 : Rat) / 33554392775329225243)
def q11EdgeS004G010082P06AtanRatio : Rat := ((4633466887170774757 : Rat) / 86202715381908450486)
def q11EdgeS004G010082P06AtanDown : Rat := ((29549827385 : Rat) / 549755813888)
def q11EdgeS004G010082P06AtanUp : Rat := ((59099654771 : Rat) / 1099511627776)
def q11EdgeS004G010082P06AtanIndex : Nat := 2
theorem q11EdgeS004G010082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P06AtanArgument = q11EdgeS004G010082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P06AtanArgument = N3.frac (33554392775329225243) (19093929831250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt5 : (0 : Int) * 19093929831250000000 ≤ (33554392775329225243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33554392775329225243 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P06AtanMagnitude = N3.frac (33554392775329225243) (19093929831250000000) := rfl
  have hInt8 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33554392775329225243 : Int) * 19093929831250000000 = (33554392775329225243 : Int) * 19093929831250000000 := rfl
  have hBridge11 : q11EdgeS004G010082P06AtanArgument = q11EdgeS004G010082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P06AtanMagnitude = q11EdgeS004G010082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P06AtanMagnitude = N3.frac (33554392775329225243) (19093929831250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt5 : (1 : Int) * 19093929831250000000 < (33554392775329225243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14460462944079225242 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (19093929831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 19093929831250000000 * (33554392775329225243 : Int) = (19093929831250000000 : Int) * 1 * (33554392775329225243 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P06AtanMagnitude) = N3.frac (19093929831250000000) (33554392775329225243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P06AtanReduced = N3.frac (19093929831250000000) (33554392775329225243) := rfl
  have hInt14 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (19093929831250000000 : Int) * 33554392775329225243 = (19093929831250000000 : Int) * 33554392775329225243 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P06AtanMagnitude) = q11EdgeS004G010082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P06AtanIndex_exact : atIdx q11EdgeS004G010082P06AtanReduced = q11EdgeS004G010082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P06AtanReduced = N3.frac (19093929831250000000) (33554392775329225243) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (33554392775329225243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33554392775329225242 rfl
  have hInt12 : (1 : Int) * 33554392775329225243 ≤ (19093929831250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119197045874670774757 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (33554392775329225243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33554392775329225242 rfl
  have hInt24 : (3 : Int) * 33554392775329225243 ≤ (19093929831250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52088260324012324271 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (33554392775329225243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33554392775329225242 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (19093929831250000000 : Int) * 8 < (5 : Int) * 33554392775329225243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15020525226646126214 rfl
  have hBridge37 : q11EdgeS004G010082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G010082P06AtanIndex]
theorem q11EdgeS004G010082P06AtanRatio_exact : (q11EdgeS004G010082P06AtanReduced - (q11EdgeS004G010082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P06AtanReduced * ((q11EdgeS004G010082P06AtanIndex : Rat) / 4)) = q11EdgeS004G010082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P06AtanReduced = N3.frac (19093929831250000000) (33554392775329225243) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G010082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G010082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67108785550658450486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((19093929831250000000 : Int) * 2 - (1 : Int) * 33554392775329225243) * (67108785550658450486 : Int) = (4633466887170774757 : Int) * 33554392775329225243 * 2 := rfl
  have hBridge16 : (q11EdgeS004G010082P06AtanReduced - ((q11EdgeS004G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (4633466887170774757) (67108785550658450486) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19093929831250000000 : Int) * (1 : Int) * (33554392775329225243 : Int) = (9546964915625000000 : Int) * 33554392775329225243 * 2 := rfl
  have hBridge22 : (q11EdgeS004G010082P06AtanReduced * ((q11EdgeS004G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (9546964915625000000) (33554392775329225243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 33554392775329225243 + (9546964915625000000 : Int) * 1) * (33554392775329225243 : Int) = (43101357690954225243 : Int) * 1 * 33554392775329225243 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P06AtanReduced * ((q11EdgeS004G010082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (43101357690954225243) (33554392775329225243) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (67108785550658450486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33554392775329225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86202715381908450486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43101357690954225243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4633466887170774757 : Int) * 33554392775329225243 * (86202715381908450486 : Int) = (4633466887170774757 : Int) * 67108785550658450486 * (43101357690954225243 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P06AtanReduced - ((q11EdgeS004G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P06AtanReduced * ((q11EdgeS004G010082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4633466887170774757) (86202715381908450486) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P06AtanRatio = N3.frac (4633466887170774757) (86202715381908450486) := rfl
  have hInt35 : (86202715381908450486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (86202715381908450486 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4633466887170774757 : Int) * 86202715381908450486 = (4633466887170774757 : Int) * 86202715381908450486 := rfl
  have hBridge38 : ((q11EdgeS004G010082P06AtanReduced - ((q11EdgeS004G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P06AtanReduced * ((q11EdgeS004G010082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P06AtanDown_exact : rdn q11EdgeS004G010082P06AtanRatio = q11EdgeS004G010082P06AtanDown := by
  have hBridge1 : q11EdgeS004G010082P06AtanRatio = N3.frac (4633466887170774757) (86202715381908450486) := rfl
  have hInt2 : 0 < (86202715381908450486 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59099654770 : Int) * 86202715381908450486 ≤ (4633466887170774757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51976156895882132212 rfl
  have hInt4 : (4633466887170774757 : Int) * 1099511627776 < ((59099654770 : Int)+1) * 86202715381908450486 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34226558486026318273 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P06AtanRatio) = N3.frac (59099654770) 1099511627776 := root129_rdn_cert (59099654770 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59099654770 : Int) * 549755813888 = (29549827385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P06AtanRatio) = q11EdgeS004G010082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P06AtanUp_exact : rup q11EdgeS004G010082P06AtanRatio = q11EdgeS004G010082P06AtanUp := by
  have hBridge1 : q11EdgeS004G010082P06AtanRatio = N3.frac (4633466887170774757) (86202715381908450486) := rfl
  have hInt2 : 0 < (86202715381908450486 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59099654771 : Int)-1) * 86202715381908450486 < (4633466887170774757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51976156895882132211 rfl
  have hInt4 : (4633466887170774757 : Int) * 1099511627776 ≤ (59099654771 : Int) * 86202715381908450486 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34226558486026318274 rfl
  have hBridge5 : (rup q11EdgeS004G010082P06AtanRatio) = N3.frac (59099654771) 1099511627776 := root129_rup_cert (59099654771 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P06AtanUp = N3.frac (59099654771) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59099654771 : Int) * 1099511627776 = (59099654771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P06AtanRatio) = q11EdgeS004G010082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P06AtanH0 : Rat := ((1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G010082P06AtanH1 : Rat := ((1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G010082P06AtanH2 : Rat := ((19092247812864034286926785229914472030275741285722114760314415071116719637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G010082P06AtanH3 : Rat := ((9022768640500581846604615408867617095155127030239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G010082P06AtanH4 : Rat := ((3316687273253880566997959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G010082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P06AtanP1 : Rat := ((873192298483295938225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G010082P06AtanP2 : Rat := ((762464790130541386059082546004783016150625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G010082P06AtanP3 : Rat := ((665778382606671288986703171520223435218038691014311637295140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G010082P06AtanP4 : Rat := ((581352556188810521032735655538630873700942820345033246075998966225997139592687890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G010082P06AtanP5 : Rat := ((507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G010082P06AtanP6 : Rat := ((443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G010082P06AtanH6_exact : hsum (-q11EdgeS004G010082P06AtanDown ^ 2) 6 0 = q11EdgeS004G010082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge8 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (-873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P06AtanH5_exact : hsum (-q11EdgeS004G010082P06AtanDown ^ 2) 5 1 = q11EdgeS004G010082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge8 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (-873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-873192298483295938225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH6)) = q11EdgeS004G010082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P06AtanDown ^ 2) 5 0 q11EdgeS004G010082P06AtanH6 q11EdgeS004G010082P06AtanH5 q11EdgeS004G010082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46cf7b79524692eb : q11EdgeS004G010082P06AtanH4 = N3.frac (3316687273253880566997959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanH4_exact : hsum (-q11EdgeS004G010082P06AtanDown ^ 2) 4 2 = q11EdgeS004G010082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge8 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (-873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P06AtanH4 = N3.frac (3316687273253880566997959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46cf7b79524692eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-873192298483295938225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-873192298483295938225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH5) = N3.frac (-873192298483295938225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-873192298483295938225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316687273253880566997959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH5)) = N3.frac (3316687273253880566997959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316687273253880566997959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316687273253880566997959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH5)) = q11EdgeS004G010082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P06AtanDown ^ 2) 4 1 q11EdgeS004G010082P06AtanH5 q11EdgeS004G010082P06AtanH4 q11EdgeS004G010082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b1524fab7430ce09 : q11EdgeS004G010082P06AtanH3 = N3.frac (9022768640500581846604615408867617095155127030239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanH3_exact : hsum (-q11EdgeS004G010082P06AtanDown ^ 2) 3 3 = q11EdgeS004G010082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge8 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (-873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P06AtanH3 = N3.frac (9022768640500581846604615408867617095155127030239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1524fab7430ce09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P06AtanH4 = N3.frac (3316687273253880566997959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46cf7b79524692eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-873192298483295938225 : Int) * (3316687273253880566997959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2896105783482851397240641937769155566565082775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH4) = N3.frac (-2896105783482851397240641937769155566565082775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2896105783482851397240641937769155566565082775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9022768640500581846604615408867617095155127030239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH4)) = N3.frac (9022768640500581846604615408867617095155127030239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9022768640500581846604615408867617095155127030239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9022768640500581846604615408867617095155127030239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH4)) = q11EdgeS004G010082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P06AtanDown ^ 2) 3 2 q11EdgeS004G010082P06AtanH4 q11EdgeS004G010082P06AtanH3 q11EdgeS004G010082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d7850419b564d76 : q11EdgeS004G010082P06AtanH2 = N3.frac (19092247812864034286926785229914472030275741285722114760314415071116719637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanH2_exact : hsum (-q11EdgeS004G010082P06AtanDown ^ 2) 2 4 = q11EdgeS004G010082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge8 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (-873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P06AtanH2 = N3.frac (19092247812864034286926785229914472030275741285722114760314415071116719637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d7850419b564d76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P06AtanH3 = N3.frac (9022768640500581846604615408867617095155127030239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1524fab7430ce09
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-873192298483295938225 : Int) * (9022768640500581846604615408867617095155127030239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7878612087881706368471604063488504783746557026839354119220415450985775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH3) = N3.frac (-7878612087881706368471604063488504783746557026839354119220415450985775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7878612087881706368471604063488504783746557026839354119220415450985775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19092247812864034286926785229914472030275741285722114760314415071116719637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH3)) = N3.frac (19092247812864034286926785229914472030275741285722114760314415071116719637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19092247812864034286926785229914472030275741285722114760314415071116719637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19092247812864034286926785229914472030275741285722114760314415071116719637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH3)) = q11EdgeS004G010082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P06AtanDown ^ 2) 2 3 q11EdgeS004G010082P06AtanH3 q11EdgeS004G010082P06AtanH2 q11EdgeS004G010082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06c2cdb7b5378931 : q11EdgeS004G010082P06AtanH1 = N3.frac (1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanH1_exact : hsum (-q11EdgeS004G010082P06AtanDown ^ 2) 1 5 = q11EdgeS004G010082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge8 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (-873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P06AtanH1 = N3.frac (1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_06c2cdb7b5378931
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P06AtanH2 = N3.frac (19092247812864034286926785229914472030275741285722114760314415071116719637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d7850419b564d76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-873192298483295938225 : Int) * (19092247812864034286926785229914472030275741285722114760314415071116719637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-3334240750185485176018943725544065139029557440662160593423820109638303614768238188289639284865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH2) = N3.frac (-3334240750185485176018943725544065139029557440662160593423820109638303614768238188289639284865) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-3334240750185485176018943725544065139029557440662160593423820109638303614768238188289639284865 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH2)) = N3.frac (1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH2)) = q11EdgeS004G010082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P06AtanDown ^ 2) 1 4 q11EdgeS004G010082P06AtanH2 q11EdgeS004G010082P06AtanH1 q11EdgeS004G010082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_227fac1f020a6783 : q11EdgeS004G010082P06AtanH0 = N3.frac (1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanH0_exact : hsum (-q11EdgeS004G010082P06AtanDown ^ 2) 0 6 = q11EdgeS004G010082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge8 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (-873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P06AtanH0 = N3.frac (1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_227fac1f020a6783
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P06AtanH1 = N3.frac (1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_06c2cdb7b5378931
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-873192298483295938225 : Int) * (1924060311194073221985113923950887725772004601404598737288477005698692777070106633121492556349311 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1680074645552038453985470836925117223266206104215673075455676225093685428556336515430526950323796968239871940577312975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH1) = N3.frac (-1680074645552038453985470836925117223266206104215673075455676225093685428556336515430526950323796968239871940577312975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1680074645552038453985470836925117223266206104215673075455676225093685428556336515430526950323796968239871940577312975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH1)) = N3.frac (1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P06AtanDown ^ 2)) * q11EdgeS004G010082P06AtanH1)) = q11EdgeS004G010082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P06AtanDown ^ 2) 0 5 q11EdgeS004G010082P06AtanH1 q11EdgeS004G010082P06AtanH0 q11EdgeS004G010082P06AtanH1_exact hBridge33
theorem q11EdgeS004G010082P06AtanP0_exact : (q11EdgeS004G010082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e5c990eac8d1ba4 : q11EdgeS004G010082P06AtanP1 = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanP1_exact : (q11EdgeS004G010082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P06AtanP1 = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e5c990eac8d1ba4
  have hBridge2 : q11EdgeS004G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge10 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (873192298483295938225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P06AtanP0 * (q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (873192298483295938225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (873192298483295938225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P06AtanP0 * (q11EdgeS004G010082P06AtanDown ^ 2)) = q11EdgeS004G010082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06AtanDown ^ 2) 0 q11EdgeS004G010082P06AtanP0 q11EdgeS004G010082P06AtanP1 q11EdgeS004G010082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0553a498ce875e5b : q11EdgeS004G010082P06AtanP2 = N3.frac (762464790130541386059082546004783016150625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanP2_exact : (q11EdgeS004G010082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P06AtanP2 = N3.frac (762464790130541386059082546004783016150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0553a498ce875e5b
  have hBridge2 : q11EdgeS004G010082P06AtanP1 = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e5c990eac8d1ba4
  have hBridge3 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge10 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (873192298483295938225 : Int) * (873192298483295938225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (762464790130541386059082546004783016150625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P06AtanP1 * (q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (762464790130541386059082546004783016150625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (762464790130541386059082546004783016150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (762464790130541386059082546004783016150625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P06AtanP1 * (q11EdgeS004G010082P06AtanDown ^ 2)) = q11EdgeS004G010082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06AtanDown ^ 2) 1 q11EdgeS004G010082P06AtanP1 q11EdgeS004G010082P06AtanP2 q11EdgeS004G010082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b190c50f7c0febe0 : q11EdgeS004G010082P06AtanP3 = N3.frac (665778382606671288986703171520223435218038691014311637295140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanP3_exact : (q11EdgeS004G010082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P06AtanP3 = N3.frac (665778382606671288986703171520223435218038691014311637295140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b190c50f7c0febe0
  have hBridge2 : q11EdgeS004G010082P06AtanP2 = N3.frac (762464790130541386059082546004783016150625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0553a498ce875e5b
  have hBridge3 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge10 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (762464790130541386059082546004783016150625 : Int) * (873192298483295938225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (665778382606671288986703171520223435218038691014311637295140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P06AtanP2 * (q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (665778382606671288986703171520223435218038691014311637295140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (665778382606671288986703171520223435218038691014311637295140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (665778382606671288986703171520223435218038691014311637295140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P06AtanP2 * (q11EdgeS004G010082P06AtanDown ^ 2)) = q11EdgeS004G010082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06AtanDown ^ 2) 2 q11EdgeS004G010082P06AtanP2 q11EdgeS004G010082P06AtanP3 q11EdgeS004G010082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b43b82448fdb055c : q11EdgeS004G010082P06AtanP4 = N3.frac (581352556188810521032735655538630873700942820345033246075998966225997139592687890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanP4_exact : (q11EdgeS004G010082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P06AtanP4 = N3.frac (581352556188810521032735655538630873700942820345033246075998966225997139592687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b43b82448fdb055c
  have hBridge2 : q11EdgeS004G010082P06AtanP3 = N3.frac (665778382606671288986703171520223435218038691014311637295140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b190c50f7c0febe0
  have hBridge3 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge10 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (665778382606671288986703171520223435218038691014311637295140625 : Int) * (873192298483295938225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (581352556188810521032735655538630873700942820345033246075998966225997139592687890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P06AtanP3 * (q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (581352556188810521032735655538630873700942820345033246075998966225997139592687890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581352556188810521032735655538630873700942820345033246075998966225997139592687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (581352556188810521032735655538630873700942820345033246075998966225997139592687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P06AtanP3 * (q11EdgeS004G010082P06AtanDown ^ 2)) = q11EdgeS004G010082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06AtanDown ^ 2) 3 q11EdgeS004G010082P06AtanP3 q11EdgeS004G010082P06AtanP4 q11EdgeS004G010082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9624571e4150c753 : q11EdgeS004G010082P06AtanP5 = N3.frac (507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanP5_exact : (q11EdgeS004G010082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P06AtanP5 = N3.frac (507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9624571e4150c753
  have hBridge2 : q11EdgeS004G010082P06AtanP4 = N3.frac (581352556188810521032735655538630873700942820345033246075998966225997139592687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b43b82448fdb055c
  have hBridge3 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge10 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581352556188810521032735655538630873700942820345033246075998966225997139592687890625 : Int) * (873192298483295938225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P06AtanP4 * (q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P06AtanP4 * (q11EdgeS004G010082P06AtanDown ^ 2)) = q11EdgeS004G010082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06AtanDown ^ 2) 4 q11EdgeS004G010082P06AtanP4 q11EdgeS004G010082P06AtanP5 q11EdgeS004G010082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94a5b2d611724b27 : q11EdgeS004G010082P06AtanP6 = N3.frac (443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanP6_exact : (q11EdgeS004G010082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P06AtanP6 = N3.frac (443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94a5b2d611724b27
  have hBridge2 : q11EdgeS004G010082P06AtanP5 = N3.frac (507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9624571e4150c753
  have hBridge3 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29549827385 : Int) * (29549827385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (873192298483295938225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P06AtanDown ^ 2) = (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanDown) := pow_two q11EdgeS004G010082P06AtanDown
  have hBridge10 : (q11EdgeS004G010082P06AtanDown ^ 2) = N3.frac (873192298483295938225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (507632574767646909829924991295580594962627051900929371453231480845620049698689298177230794699205556640625 : Int) * (873192298483295938225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P06AtanP5 * (q11EdgeS004G010082P06AtanDown ^ 2)) = N3.frac (443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P06AtanP5 * (q11EdgeS004G010082P06AtanDown ^ 2)) = q11EdgeS004G010082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P06AtanDown ^ 2) 5 q11EdgeS004G010082P06AtanP5 q11EdgeS004G010082P06AtanP6 q11EdgeS004G010082P06AtanP5_exact hBridge19
def q11EdgeS004G010082P06AtanSeries : QI := ⟨((15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455 : Rat) / (693 * 2 ^ 507)), ((15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS004G010082P06AtanShifted : QI := ⟨((71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603 : Rat) / (330448150634765625 * 2 ^ 507)), ((14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS004G010082P06AtanPositive : QI := ⟨((29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431 : Rat) / (66089630126953125 * 2 ^ 507)), ((145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS004G010082P06AtanValue : QI := ⟨((579140025801 : Rat) / 549755813888), ((289570012901 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0a1e6d9843fb2dde : q11EdgeS004G010082P06AtanSeries.lo = N3.frac (15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8023a0ce276d0fe : q11EdgeS004G010082P06AtanSeries.hi = N3.frac (15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanSeries_exact : atser q11EdgeS004G010082P06AtanRatio = q11EdgeS004G010082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P06AtanRatio q11EdgeS004G010082P06AtanDown q11EdgeS004G010082P06AtanUp q11EdgeS004G010082P06AtanH0 q11EdgeS004G010082P06AtanP6 q11EdgeS004G010082P06AtanSeries
    q11EdgeS004G010082P06AtanDown_exact q11EdgeS004G010082P06AtanUp_exact q11EdgeS004G010082P06AtanH0_exact q11EdgeS004G010082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P06AtanDown = N3.frac (29549827385) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G010082P06AtanUp = N3.frac (59099654771) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082P06AtanH0 = N3.frac (1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_227fac1f020a6783
  have hBridge7 : q11EdgeS004G010082P06AtanP6 = N3.frac (443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_94a5b2d611724b27
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29549827385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29549827385 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G010082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (29549827385 : Int) * (1745877704176935903569014515684644442259630390019467817541387032840012566580887948522015009986331981532815692685510590257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (51590384793748549448673384373040618363871677378975500797910661913899697663696058518852309417475161263599711431876045032683812787945 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanH0) = N3.frac (51590384793748549448673384373040618363871677378975500797910661913899697663696058518852309417475161263599711431876045032683812787945) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29549827385 : Int) * (443260854746355182742893366978793590809196121504904336054168226611478994674662774164382541815097058033911410065014238525390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13098281744282353607952629829684809563956067861081409561338703106120767752189619209642741725743662651923409643803122375992509908447265625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanP6) = N3.frac (13098281744282353607952629829684809563956067861081409561338703106120767752189619209642741725743662651923409643803122375992509908447265625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13098281744282353607952629829684809563956067861081409561338703106120767752189619209642741725743662651923409643803122375992509908447265625 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1007560134175565662150202294591139197227389835467800735487592546624674442476124554587903209672589434763339203369470951999423839111328125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanP6) / (13 : Rat)) = N3.frac (1007560134175565662150202294591139197227389835467800735487592546624674442476124554587903209672589434763339203369470951999423839111328125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((51590384793748549448673384373040618363871677378975500797910661913899697663696058518852309417475161263599711431876045032683812787945 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (1007560134175565662150202294591139197227389835467800735487592546624674442476124554587903209672589434763339203369470951999423839111328125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanH0) - ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanP6) / (13 : Rat))) = N3.frac (15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((51590384793748549448673384373040618363871677378975500797910661913899697663696058518852309417475161263599711431876045032683812787945 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (1007560134175565662150202294591139197227389835467800735487592546624674442476124554587903209672589434763339203369470951999423839111328125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (15592237055254142410952971121198599961155901802342899405133391756567128140735368309292570194558980936571570307880087499022638132956078557095919675842852705 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanH0) + ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanP6) / (13 : Rat))) = N3.frac (15592237055254142410952971121198599961155901802342899405133391756567128140735368309292570194558980936571570307880087499022638132956078557095919675842852705) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59099654771 : Int) * 549755813888 - (29549827385 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G010082P06AtanUp - q11EdgeS004G010082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((15592237055254142410952971121198599961155901802342899405133391756567128140735368309292570194558980936571570307880087499022638132956078557095919675842852705 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanH0) + ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P06AtanUp - q11EdgeS004G010082P06AtanDown)) = N3.frac (15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G010082P06AtanSeries.lo = N3.frac (15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a1e6d9843fb2dde
  have hBridge52 : q11EdgeS004G010082P06AtanSeries.hi = N3.frac (15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8023a0ce276d0fe
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanH0) - ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanP6) / (13 : Rat))) = q11EdgeS004G010082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanH0) + ((q11EdgeS004G010082P06AtanDown * q11EdgeS004G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P06AtanUp - q11EdgeS004G010082P06AtanDown)) = q11EdgeS004G010082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c3a7446da6d08878 : q11EdgeS004G010082P06AtanShifted.lo = N3.frac (71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7585163998c798ea : q11EdgeS004G010082P06AtanShifted.hi = N3.frac (14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanShifted_exact : atanS q11EdgeS004G010082P06AtanReduced = q11EdgeS004G010082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P06AtanReduced q11EdgeS004G010082P06AtanRatio q11EdgeS004G010082P06AtanIndex q11EdgeS004G010082P06AtanSeries q11EdgeS004G010082P06AtanShifted
    q11EdgeS004G010082P06AtanIndex_exact q11EdgeS004G010082P06AtanRatio_exact q11EdgeS004G010082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P06AtanSeries.lo = N3.frac (15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a1e6d9843fb2dde
  have hBridge9 : q11EdgeS004G010082P06AtanSeries.hi = N3.frac (15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8023a0ce276d0fe
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (15592237055254141014474625153864592220975521499023972047971079798195308754932098687493792922650348277737721701671130917034502262869339085894478667542071455 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603 : Int) * 1000000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G010082P06AtanSeries.lo) = N3.frac (71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (15592237055518225875963833256983200410404762184408790336879830356121009460684145483975443433663396479714026354756767194245677047710295530624453218532947809 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961 : Int) * 1000000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G010082P06AtanSeries.hi) = N3.frac (14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P06AtanShifted.lo = N3.frac (71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3a7446da6d08878
  have hBridge21 : q11EdgeS004G010082P06AtanShifted.hi = N3.frac (14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7585163998c798ea
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G010082P06AtanSeries.lo) = q11EdgeS004G010082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G010082P06AtanSeries.hi) = q11EdgeS004G010082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_595c6c74d44480b7 : q11EdgeS004G010082P06AtanPositive.lo = N3.frac (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ec9697871224ff6 : q11EdgeS004G010082P06AtanPositive.hi = N3.frac (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P06AtanPositive_exact : atanP q11EdgeS004G010082P06AtanMagnitude = q11EdgeS004G010082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P06AtanMagnitude q11EdgeS004G010082P06AtanReduced q11EdgeS004G010082P06AtanShifted q11EdgeS004G010082P06AtanPositive
    q11EdgeS004G010082P06AtanReduced_exact q11EdgeS004G010082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P06AtanMagnitude = N3.frac (33554392775329225243) (19093929831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt7 : (1 : Int) * 19093929831250000000 < (33554392775329225243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14460462944079225242 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P06AtanShifted.lo = N3.frac (71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c3a7446da6d08878
  have hBridge24 : q11EdgeS004G010082P06AtanShifted.hi = N3.frac (14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7585163998c798ea
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) - (14325930956655492575160691324192546250364964165844037694082594395382806061261226676951553697859349032164053159867259128580896005455060164055917014398267517949890606722961 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P06AtanShifted.hi) = N3.frac (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (71629654783151537400788020952207472902469652169889718554971947399783758049055169852311264867580566050439773472907256031294502764172861162463281743231418150478764760322603 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P06AtanShifted.lo) = N3.frac (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P06AtanPositive.lo = N3.frac (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_595c6c74d44480b7
  have hBridge46 : q11EdgeS004G010082P06AtanPositive.hi = N3.frac (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ec9697871224ff6
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P06AtanShifted.hi) = q11EdgeS004G010082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P06AtanShifted.lo) = q11EdgeS004G010082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P06AtanValue_exact : atanI q11EdgeS004G010082P06AtanArgument = q11EdgeS004G010082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P06AtanArgument q11EdgeS004G010082P06AtanMagnitude q11EdgeS004G010082P06AtanPositive q11EdgeS004G010082P06AtanValue
    q11EdgeS004G010082P06AtanMagnitude_exact q11EdgeS004G010082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P06AtanArgument = N3.frac (33554392775329225243) (19093929831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (19093929831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19093929831249999999 rfl
  have hInt7 : (0 : Int) * 19093929831250000000 ≤ (33554392775329225243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33554392775329225243 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P06AtanPositive.lo = N3.frac (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_595c6c74d44480b7
  have hBridge10 : q11EdgeS004G010082P06AtanPositive.hi = N3.frac (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ec9697871224ff6
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1158280051602 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7226404246853672107652534334637612199589327965650602707989352572280260848865247003609887364917575071029293240961318656407557406457647079855173479210017965689614375059456 rfl
  have hInt13 : (29171238849648024796333014782826306020010322819454802746662189120754170264957038145405353505603480278770961912995295510861391433434160267522928711222628936646497839288431 : Int) * 1099511627776 < ((1158280051602 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20464754093869305381594785732519690198923036999044757388591713322380636623161601953105275891696824109946835568858006651324224317007911726125742897980382034310385624940543 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P06AtanPositive.lo) = N3.frac (1158280051602) 1099511627776 := root129_rdn_cert (1158280051602 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1158280051604 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36132754304509928526213327993511082186994281977169208866658849557815657743355207162641159930487988955078391929261510346579127956536641994566165155175939736750676919713791 rfl
  have hInt17 : (145856194248366049457372788541404862886637965758283416208714779305018507584450680906839793586534251728153180972820877145441337650518724128124241427959703092652700379164117 : Int) * 1099511627776 ≤ (1158280051604 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102323037399104958920023272342275429805567542846307591616246479915488829616779037620934656352584006949802252119835116192079780660791152035338416730776060263249323080286208 rfl
  have hBridge18 : (rup q11EdgeS004G010082P06AtanPositive.hi) = N3.frac (1158280051604) 1099511627776 := root129_rup_cert (1158280051604 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P06AtanValue.lo = N3.frac (579140025801) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G010082P06AtanValue.hi = N3.frac (289570012901) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158280051602 : Int) * 549755813888 = (579140025801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P06AtanPositive.lo) = q11EdgeS004G010082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1158280051604 : Int) * 274877906944 = (289570012901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P06AtanPositive.hi) = q11EdgeS004G010082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P06 : EV := ⟨⟨((-134159798757 : Rat) / 1099511627776), ((-134159798753 : Rat) / 1099511627776)⟩, ⟨((325603429025 : Rat) / 1099511627776), ((162801714513 : Rat) / 549755813888)⟩, ⟨((579140025801 : Rat) / 549755813888), ((289570012901 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G010082P06AtU_exact : edge q11EdgeS004G010082P06U q11EdgeS004G010082Y = q11EdgeS004G010082P06 := by
  refine q11Edge082_exact q11EdgeS004G010082P06U q11EdgeS004G010082Y q11EdgeS004G010082P06LogArgument q11EdgeS004G010082P06AtanArgument q11EdgeS004G010082P06LogValue q11EdgeS004G010082P06AtanValue q11EdgeS004G010082P06
    q11EdgeS004G010082P06LogArgument_exact q11EdgeS004G010082P06AtanArgument_exact q11EdgeS004G010082P06LogValue_exact q11EdgeS004G010082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P06U = N3.frac (100663178325987675729) (86133886866642605000) := rfl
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
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (100663178325987675729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100663178325987675729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P06LogValue.lo = N3.frac (325603429025) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G010082P06LogValue.hi = N3.frac (162801714513) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (325603429025 : Int) * (1099511627776 : Int) = (325603429025 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.lo) = N3.frac (325603429025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (162801714513 : Int) * (549755813888 : Int) = (162801714513 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.hi) = N3.frac (162801714513) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P06AtanValue.lo = N3.frac (579140025801) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G010082P06AtanValue.hi = N3.frac (289570012901) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((325603429025 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-773908198751 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.lo) - (1 : Rat)) = N3.frac (-773908198751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (100663178325987675729 : Int) * (-773908198751 : Int) * (94705210155416038859582996480000 : Int) = (-77904059018815825616455470814479 : Int) * 86133886866642605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.lo) - (1 : Rat))) = N3.frac (-77904059018815825616455470814479) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (579140025801 : Int) * (591907563471350242872393728 : Int) = (414677213066722821603046875 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P06AtanValue.lo) = N3.frac (414677213066722821603046875) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-77904059018815825616455470814479 : Int) * 591907563471350242872393728 + (414677213066722821603046875 : Int) * 94705210155416038859582996480000) * (94705210155416038859582996480000 : Int) = (-11555704928140174159967970814479 : Int) * 94705210155416038859582996480000 * 591907563471350242872393728 := rfl
  have hBridge57 : ((q11EdgeS004G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P06AtanValue.lo)) = N3.frac (-11555704928140174159967970814479) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((162801714513 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-386954099375 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.hi) - (1 : Rat)) = N3.frac (-386954099375) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (75764168124332831087666397184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (100663178325987675729 : Int) * (-386954099375 : Int) * (75764168124332831087666397184 : Int) = (-62323247214972129950503586511 : Int) * 86133886866642605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.hi) - (1 : Rat))) = N3.frac (-62323247214972129950503586511) (75764168124332831087666397184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (289570012901 : Int) * (295953781735675121436196864 : Int) = (207338606533719421985859375 : Int) * 17226777373328521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P06AtanValue.hi) = N3.frac (207338606533719421985859375) (295953781735675121436196864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (75764168124332831087666397184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (75764168124332831087666397184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-62323247214972129950503586511 : Int) * 295953781735675121436196864 + (207338606533719421985859375 : Int) * 75764168124332831087666397184) * (75764168124332831087666397184 : Int) = (-9244563942339957922123586511 : Int) * 75764168124332831087666397184 * 295953781735675121436196864 := rfl
  have hBridge77 : ((q11EdgeS004G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P06AtanValue.hi)) = N3.frac (-9244563942339957922123586511) (75764168124332831087666397184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (94705210155416038859582996480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-134159798757 : Int) * 94705210155416038859582996480000 ≤ (-11555704928140174159967970814479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51460468085229582444373575991296 rfl
  have hInt80 : (-11555704928140174159967970814479 : Int) * 1099511627776 < ((-134159798757 : Int)+1) * 94705210155416038859582996480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43244742070186456415209420488703 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P06AtanValue.lo))) = N3.frac (-134159798757) 1099511627776 := root129_rdn_cert (-134159798757 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (75764168124332831087666397184 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-134159798753 : Int)-1) * 75764168124332831087666397184 < (-9244563942339957922123586511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3191327914947530340905779199 rfl
  have hInt84 : (-9244563942339957922123586511 : Int) * 1099511627776 ≤ (-134159798753 : Int) * 75764168124332831087666397184 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72572840209385300746760617984 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P06AtanValue.hi))) = N3.frac (-134159798753) 1099511627776 := root129_rup_cert (-134159798753 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P06.g.lo = N3.frac (-134159798757) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-134159798757 : Int) * 1099511627776 = (-134159798757 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P06AtanValue.lo))) = q11EdgeS004G010082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P06.g.hi = N3.frac (-134159798753) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-134159798753 : Int) * 1099511627776 = (-134159798753 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P06AtanValue.hi))) = q11EdgeS004G010082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P06.l.lo = N3.frac (325603429025) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (325603429025 : Int) * 1099511627776 = (325603429025 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.lo) = q11EdgeS004G010082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P06.l.hi = N3.frac (162801714513) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (162801714513 : Int) * 549755813888 = (162801714513 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P06LogValue.hi) = q11EdgeS004G010082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P06.a.lo = N3.frac (579140025801) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (579140025801 : Int) * 549755813888 = (579140025801 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G010082P06AtanValue.lo = q11EdgeS004G010082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P06.a.hi = N3.frac (289570012901) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (289570012901 : Int) * 274877906944 = (289570012901 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G010082P06AtanValue.hi = q11EdgeS004G010082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P06_exact : edge (q11EdgeS004G010082X - pinnedEdge 6) q11EdgeS004G010082Y = q11EdgeS004G010082P06 := by
  rw [q11EdgeS004G010082P06U_exact]
  exact q11EdgeS004G010082P06AtU_exact

end Li2Lean.P0.Q11Data
end
